import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045e8b9)) (.fork (leaf 0xf21642b855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xba16c2a81d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8569236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2022043f87d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122894)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1de39c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc157b2f4)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21642b819) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x10e1dd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394668c5)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x103163) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbd5732e4)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10d1ef)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b616c2581b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61dc39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb4561234)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd45a1246)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3344e88d)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f897) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0xc21742a84d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba56d236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043c871) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd9dac248)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1c5)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x10b13f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd259d338)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1422744681d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc357f23c)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdfdb836e)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x108a0f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xc217c2d857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbf57723a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1161ef)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdcdb2362)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19231c62889)) (.fork (leaf 0xc21742d84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021842c851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b42682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be35c4f897)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10e18d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12222408809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6334658c3)) (.fork (leaf 0xba16c2681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x115195) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb956b236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b617c2d84b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb155b2b4)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1aa3144a855)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc35863)) (.fork (leaf 0x1131a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xee1a433863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d80a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1121ef)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10d1c7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb5563234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f88e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3544e895)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xf21642b849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10d18f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea35469895)) (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbc5712e0)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde19c27847)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x123816)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc3d802fe)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21642a819) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xc217c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc05792f0)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12681c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11b806)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x10218428821) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe35bf37c)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8a1)) (.fork (leaf 0xb215c2a819) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec568ab)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b2354698c5)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc31853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f879) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61742d81b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116a2b)) (.fork (leaf 0xee1d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xb0d5a2b2)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1101ef)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4d62234)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1dc33827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd4da2246)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635469893)) (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11f80e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d44e895)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbbd702de)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe15c27847)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846e8a1)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c69857)) (.fork (leaf 0x1ce19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd2d9e33a)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f44087d)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe05b924c)) (leaf 0x1141bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce1dc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344668c9)) (.fork (leaf 0xc217c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbfd782ee)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 4 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xc21742d81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb6d66234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc758723e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b897)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe35bf24e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235469855)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f841) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1c5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x17a2844e88d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdfdb824c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642a849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c31827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1742681d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c470881)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d88a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1111c7)) (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb5d64234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842e851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc658523e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b43584d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2dc4f897)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xde19c2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10e1e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a473867)) (.fork (leaf 0xe618c29833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbcd722e2)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61d439833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10c17b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x123896)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469853)) (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc4581300)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2b44e88d)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a228448889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021c434851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122814)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215422815) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe3dc037e)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286c53d438f8ac22b0c2ab426f94d209bc560826a871b198c34c438b944a1fdc52743898e0a269a1c3c6650d310e162d3835886eb1b740b7436b94d6142c1b943638ada15721b0ca650a160bca1adceb7031e3ae21acc903123e0d2a1abc7590eae05aa1a5c84711d10cee43e833a868719ac34c43418eaa1d4c0b5433f94c61f4c33e40a58e0a269a00cc01901490cee43d816a83bf077c532433994d21f94102826c84d709ac534432f91021d54315431b94ce1d3c5158780863321fc0b5431786ea29aa13aca69053e09d2189c27514d10c362ad8a6e860f0c0c17e816885970c3416542f982ea1d1c36b86ce85ef05d436b87010d9d0bd620183ff02d90bce0ec8a6485e327dc53742ef945229ba176c68114c50bae489891914f50ba651b8a6685af22f416b42e7876e0ee40b442d7917e05ba16ac68514c50b2e18381688593155c162c3b5076605a2161c3a5074205a2160c3a9074e05a215fc46708e60af643088ea85770dec1c0816c85733b64774421b843634fa15bc21b1a790ad610d8d3a8567086c69c42b1843634da0cfc19f18a50abe0cf8c50855b067c62742a9833e3132153c19f189507360e68c44853307346214297839a310214ac1cd187d0a3e0e68c3c83a7074c613428d83a63092145c1d318450a160e98c208503074c60f41e183c22f1a13ec1e11789099e0f08bc284c707845e040f581ea2e9a0e7c1cf172d097e0e78b9483a307445c441a783a22e1a0d1cb790346069c5b5425983462d9a12bca61106508ee530860a8147297c051422f875e05a2116c2e506d9089635886b314f5088640e89731275087e6a88d53043b0b9c535421b9a66000469a421983aa29920aeca5f038e057210aca6500ae29aa0fdcb9f01322e820fcc65714cd074e60d81751839073661c8c3b038f299c37741ab98522ad461541a598aa315c0d0c19914c9067e62381791891002e5e5800b03860784600819f176e2f1c5eb800b18062fac5ee419f97e62eb45528bae801707e40fd81e11792070c5dd81d31756073c5ce81cd034206940d581c7033e002c7738ee51659002e0058b3a833f067c5a441c7838e2d4a0d5c1ab16c106960d28b70834306845c041cd839a2e3a0fdcbcb17b507e65f78bdc8347068c5aa817116ad068e0d18b5883c32ef40bb8bbe838703d40e98ba881eb07840fc81c3034e068c5bd8b7d16ea2da45b58b6516b203d45ab41f983a22e2a0f0c1cf1731074e0e981d1039a2e320e9c1cf173507465c180031709073e5c88173172507360d081c316fd06860d281a116dd06960d581a516bd06ae0e381ab16a1071e0e381cd1dca3b8c59541cd80162ce20e3c19f168d070e0d081a716d906860d281a116b906960d581a5169d06ae0d581c31dc63b8459441c380162cda0d5c19f1689069e0d081a316b506860d281a1169906960d281a71dc23b7c59341a780162cd20d2c19f1685068e0d08b4b0346069476e8edb164506960058b308347067c59f41a18342068c76f8edd1649068e0058b3283432d040cfca5f1679002e52d8b2e80130024576800a833b0024575800a831f0024574800a83130024573800a82f7002456f800a800f0024563800a800b0014545800682f30014544800682ef0014543800680070014542800680030004541800282eb0004540800282e7000453f800282e3000453e800282df298452e8a7682db297c52d8a7482d729745308a7282d3296c52f8a7082cf002c52c800882c3002c52a800882b7002c5298008829b002c5288008828729240054141948a002a09fc92b001504f641d8006827720e40034139901e000a09bc80d000504d640580028267201c00141319006002a097c6f9000d04b637a800682571b3400141298d92000a08fc6c70005047632f80068237196400341198c4e000a089c6250005042e3118002820f187c00341058c3a001a080c61b000d03fe30c800681fb185c00340fb8c2a001a07cc5e9000503de2f2800281eb178c00140f3800e178400240f1800e177c00240ef800e177400240ed800e176c00240eb800e176400240e98006175400040e78006174c00040e58006174400040cf8006173c00040cd8006173400040cb8006172c00040c98012171c00540c78012171400540c58012170c00540c38012170400540c18b7a002205fc5b9001102ee2c480088173161c00440b78a36002205ac2f9000902ce17a800481630bc400240af85de0012056c2ed000902ae175800481530ba400240a7858a000204bc2c30001025615f800081230af4000408f85660022046c179000902260ba8004810f05c4002408182de001203ec16b000901ee0b4800480f3059c00240778286000203ac13f000101ce09e800080e304e4000406d81760012035c0b9000901a605b800480cf02d4002406581660012031c0b100090186057800480bf02b4002405d8152001202dc07d0001012603d8000808701dc000404180e6000201ec06d000900ee0338004806f0194002403580c20012017c05f000900b602d8004805700b4000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x181667a860399be17fe66485f7996617c665185eb991a0a9e63c828f834a3192140cc0b03f5069627781a5054e0a3c6168c09050106960d28c5889df2fd415ccbcd17c1069e5b281a684fb2d8c0d341e18572078413e8ece83c3078476b42b9857213bc13e8ecc89df078476a43fb87f63a3c2778e8487f70fec74c45198a323a342778e828a330fec74b44d989b23a2c2778e8089b30fec74a42b7856e13dc71142b787b638ba15ac2b509ee388215ac3db1c590ace15984f71c390ace1ed8e28855b0ab4159821f1ab90ace2888d6a855b13fc6bc42a985520ab410f8d5a855b14446b442a989fe35da14bc2970552087c6ac42a98a22359a14bc4ff1ae90a5614a8297043e355a14bc5111ac90a5627f8d728437086c14a85491a450a562898d30850b0adc14285491a410a162898d2e84c70ad413185491a3d098e2898d2c84bf0acc12f85491a39097e2898d2a84b3096415681d118620a5a12cc1a518b907ee0fd82a9052a0a1461741fb834a316a0d3c26309b207ec12f81a704b214622f4c5ff14c50b26537857d059113360b986310c550c460008310899305cc264447d82e21332203c175080d11ee4b7897108fa11ea1c5c1730c550cbe0b9832e801300241c545e78012293a2f2c51d0ff9134e1fa8acf07ed0e76068817301420e7410184d28bc70fe455183f28b6b298c33f8af505a909c6534826d157a09c22b0c443033a13c42c985b4837706e455981ba8ab729bc2b08ac50ab502f60bb80bc8abf157c53745578aae29ba2f0c56114dd177e3c48a668bbb1e1453345db8f0e299a2ecc78314cd001e00388048baf00044084189831227720c7c18f1479175600288408ba706742da45d18cfa298a2e7c67f14c517363de8a688b971ee453445c982ee1982051c1f901450b1e00082c68b8f05ec496414582ea051223fc17b08fd17160bc86fc80ff05cc03f45c382e200c20edc1db14c90bee00282fa8a43062429041d783ae2992037c00300dd17060ba86ce86df0dbc53545bf833a291a1bbc37714d50db61b68a6a8b7b27dc53745bb8012293a2dcc9f114dd16de4fc8a6e8b6727cc53745598ab229ba2d8c27114d109ce1398a688b5f05cc31545ab8f8229a2265c7bb14d113163db8a68851700242df4267898a132c53c41d18516298c0e88c0f180a1aa460341d184ce2f745f18bcb03a111166f684451bdd162e5378a2b0e9e130a2c4c0d701a605a22c3c9a71632268a28cc51916ed13a62748eac8b0b13a4755426784ce2ff20fdc1fb1745136626c8bb08b0727244d345038a1a140c53c457f9d0e273474445779b4a0e0c6d343a582e60e94269456f99b61e5c66e455d99b61e7466e45499a32147468b45478f02299a2a1c2f50a6b0e5c21e83d48a6703642d3827683bb0774532452b94d2063413f82728a4f142c0c184ea8a3f1c04384816a8a3b1fec533420f841e08340b4451b8caa1a521c7c38f14dd0dce0c6826c83a70dcc53541cd8e161c340b541c382e217aa0d5c86d10d205aa0cfc40107fa29e207ac8e916362392005c1ab0a36067c0e681cf186e074c0058bcb01ea2f4c5ee8be680172f740e18beb17fe002c60c451b834a31820d5cc7318e2146c0d58c628a37073c6198299055e0a360d28c5e839f0a3428d826717fe073c0e18bec8a3730541338bfb17e6304c6038ab11809099e0e78be9179607460d18bce839f068c07a8bd48347099c28d851d039e074428c81a28a3b07ec5d2451b89b22eca28cca6b14ca2dd402c8b728a2734940038d268a23357c0028d6089ff35b44288d6e89ef38641d08e1a89df39f427e8e7e89d33aa425b8ea684fb3b240ce8eca83c33b440048ed2838703d45ec81e109b2070c5db40f584fa13a40fd80f489d313645da41a598aa0694534870f18ad139e0ab81e303b9139653281e700960bca125ccdb04963372270ca6f06820c644f844d9975a07e45d744d3811601fa0ecc399059a0f520eaca6503aa01ec0ec44d194de281c39e89f686230b7c18882c6894329bc43584a0899f18ec3b844cd8be617aa264c8730c6a18aa263c93b162624f2261ca6f13e22c744fb422f875608ba260c06d00ce08ca25fc55d14dd12f65378a2913e112ee1f780ad07e912e60c684f5037106860d0870714d112de504856f14dd12a634b811b094b1a8c0b744a1940a27e224fc4ed09e229e224bc68314c505060c1813f829e078c0de4131827e04c40a08a7a892b12342458168817729ac1d083768173001405d80b905f5046e34b811b0d2911f635f86c114f511ee4ba897112de25cc0b786bb0d7a29ea23cce5d12ee397a23bc2bb062d11ce44088e488db1b0c3628a7a88cb18d433e44598e661cc453d445794ca29ac1dd850b06c20db40ea80ab08ab01ec0b6431991020c62228c84302d5113643f884311cd112e44088e6888f29a43f9874f0f79111646488c502dd0dc61b88a6a8883323c652443b821604a40b5441f905e05aa208c62d065d09b61368a68881b29940ef8ab705e510262878372880f1b6436743fb9d22062474943e99bda10146f743e39cba397c4c0898302dd0ce63e9833887c30e6c2ad43dd9b9237621edce2502f6389a1dcceb307710f1e56c855e878b1e2c53343bd8f7a29a21ddca6b0a160dc21adc35b1d790ee61ad8eba876f25c44b78a7a874311b45354395944a) (ReplayFast.packedGroup 6 0x1462309c57f0c25197e718865e8cbb38c432e42b58fd60ad215bc7eb1c160ada42fce311c6921767188e3690b306dc01b81bc832b06440ca8168862729a41398aad0625214e4d689b314f52106438887302d520fe66d824919b90c16182830b02d120f6537874f145a16e237cc6f910771d3c5334839980e1aa460247979b960fa43cb483794d21d3c53484470fe62c0c3db48338d7e24f2418c81b1281209e7338478902f207c0b74813834e09f463b82a6902323f4473480f86fa0dfc53c480d85760b6c1bb45ef8c0e17bc0e1480b94d615dc6d948098aee36ba403c35b0c2e0ee43f4478b8fe61d343c54805839a268a401c9bd0eb520061d0836c8fff142c28b88470ffb26d44d447fb8fa6298a30ec21d0175002e13e861d00161e0c63a400b84b2002a13ecc2902a230aa0d3c27d008a069a3f5ce0f08a638323f4cec703c11f9e32785ae8fcb063428384ea8fbf36446cc440994d60b9420447d583f219541f947d1945627ea3e5c3a112360fe216ec2dd07fe178a09ec13d12d11f1e172846107f10bde0b586ed05ed03f634c80fd0d291f0653186a30bf61ca43dfcaf30b9d1ef635286a714f51ca63948a628f771a8432586988f73193c1c547a9853e09ba3d3c2e1058d1e8601c85c2827b04f44b147459b8a375c6f287448f1b19543c6479b9026175a0fbcc8903ee322a3ccccdb0f3e33723cbcdd10f2b37846f9478b8c9e151a0d1cbdd03451e26194832b036d1e1e6d787859b0636623c1cc8903d6322a3c0cded082a37ba3bfce3f1ca11df614682ae8eeb32c465c4773843a0fe23b7ccdb0f463372096c5db025a151a18ac315061e05a2100c201040605a23a2c6590cea196c702865d056a1d123b5c78f0ed51bde53387910ded1db62e0816a8ed71e5453d47699baa1d9e6f28df48ecb35041688d428ec705cc0b4475d8db605aa3adc51f13491d163308e370e6a390c3a0ce551ccd106e20d816c8e6b19b4309835b0c2e0a341dc82ae8e671e4c0b747318f261722397c2a114f11cae65c8cce8b6318cc2d7412f926e04bc49f426b94d209ac55d85b08e5317ec392c6a3092d1c864da86c88e3f1a8432686988e3b29bc10287118ada1562387c6510b5d1c1e53186410fba174237fc1c712c51bf653186a10c760bb2364c6bf0d910f161e28a668df723dc48283b68df315f42c085b88def1bac2ef46f5935e26a2379c4c51606173234fc64b0d421a7a378c07304611bbe149827f0b991b96531847b0d7e17e42da46e38e061bfc0b545d98c961e6c2ec46d7829605640a246d382f20bd2368ca630f9a1a8431d890305d91b3e37f84068d9b298c31e86a105d91b2e53188fd0c7a1a843e982ec8d9324fc49e881d0d8f1b7c0b746c59032175a361c7cb0d831c143e143c58c961e4c0f9c3c51602176a0f6c1ed03e60bd235fc97312ea05ba359c52d0d651af60f386bb807e06ea35ccaa107a51ade2b686b3896e16ca358c705136e26aa356c2cd058d1a4e537856d041612fa348c56d01160f32344c7f314cd1a1e0f181e705e91a160bf818509891a0e244848702d106d60da8ab9036d1a060df867d83c6079c0b6467b852609fc2234679909e239233bc14b046119d61f48df489b3398426c466f9c7a394a308ce3d1c9d0ace7198e110565183e6f88dfe8c1737346f146059b9a377a301cdab1b81087e10f8d948bff35fc6ca45139afe366a27fc51309fd17de6708cf68be3338467e447588ea332a2f5ccb51995152665a8cd0854f0a9c65241a5834a3202288cc6719010ac60d28c7a852b319c63d425f84be18446e7425f84be182c6e1425f84be15246d6425f843e14446cb421f843e097c14a82b11a91087e10f8d8084bf16b412f86051a1d16b6277860319f113be27485ff19c513a623a85f7199911d623a85f1196d11d615385eb194d0a9e14782a719210a3e0d2828f18f9069614081a518d100c6007800d02e2014c1838030882305cc3248410857329043ff42ab9482183a0fdca3f104d0596155816481c711d4071415f8b5a057a0d1c1a317ee07ec2778c0c8503068c14082b917f10fee1fd84e88c2b1854274461987f61862336c6150c3119a672d8e6c8ccf396473646639cb639aa330ce591cd5197e71c8e488cbb38e4723465b9c120ada32ccdeb1bf5195e6f48dfa8c8b37ac6fc46439bd237e231fcdc91bb518e66d08db68c63368c6db462b9b4636e2314c2ad1b15086e681821a8c4f341410d462599ae33b2311ccd919dd18866568cc08c3f32bc661400b8016327230ec00b1935068e30e81a317a118765e68be483c33b040f042af9d7e078214ccec11d890a3675f8ec4839f073c6424259839e320a005c1cf0016321a0e8c25918d5073e30e828d055e0a640e881cf1869187612c8c6e8c37096463641e19d8607821adceb506b513a675284e88c333a8c27445859d42161230bce9f0b090fee73d83fa8c2b39e41fd45199cee1462309ce750a31136673984d889ef39c426c42b79c2e0ada15ace1505690f6e70983db09ee387a1edc3db1c5518466df860b9b5215266c98511843e35f2156cd4f05590aa66a682a8852f352c14b44ff9a8e0a5210fc2b109fe14446a2821f1aa914462888d6289ff13fc6b8421b9a2a086a142cd130509098e68882628a27343412f42b18c0a0ac42898d0b0a92346a289c5131a51))) (q (q (ReplayFast.packedGroup 6 0xb40df4ac78caa03f2562c939162224f2561ca6b00ae119c1b64ac183d2079453c4abd8c6a16ba55dc9a9160a268a55bcc630a22324c64a878318ea0a524a7c1ab129d2ad651885ba956328ac39e8a0713f52abe51a857d12c52ab618c88e495531fcc34c46c18fe61b02553c1cd0fe61f0a552c39f07422b6c4724aa3846e26fc04482ba9543026416a4a9f842a0862545c0cf15151826304836c953b18241b848d9888629e202cca6500b20752419c8410c1d205e531863d0d42125a242ca050d7e20cc46c86dd102d120e241848514952a6e7318518952b08dc550823895230bd45424a8f90d627da0fac179094907be0f781f505e92a3643b891b11c92a2e28f847c951309fc0a04a8799b6091466e4a8587a62a841ea4a838ae6174a540c3a112360bd42694a7f909a213c1a04a7d94d209b4555827293ef281408348ad8fe613123adc9b70eb522a6507818e8c47188c6628cd290bb22a445688e49047213c4d24765840a09da32fc011002e08bc16f846107dd041e53785b3161e16da080c10702021a6a110c6c90d7e12dc57f8a1912760884411816f0da60f5232ec84713ed0ade15b865e852f0adc32e426384c60a5a12cc259192d073e0e78c988cbf217432f43db90ba3912156c3db1be2380a154c2a90eca0ab46c64a778552362242fc2a91b0d0f6e1ed885e856b381c15a4a4b81b6292a28bc51714c9115e4768456949303ac52448159056205253aca6f040e1ae2539c4610742298245ac29f116929c63f786a50d2d1b5e0be86d685ef03a417b43a7890e0e9a387c8790e1d297643f86c48f171e2c53346f38de629a2412c2d114ba2092288c4ff0a2129b631a832f8ca60cba530c8fd11d5297e0ba816894b70edc23d87d905d92966427884d02d5295e51485b694ab29bc24a855894a712541634a519c0a0ad2527c0550b85293627d85d2949703740b44a498d7e1b7c49c4a478db61702522c973105a2592431c863105e183a521c80f06a9290653785a7097d285e50b85be947f0bdc0b54a3d88ce10d251dc0db00fd0bde07280cd0e720bda15ec8fd0579186e06880d502d10e4e30d865c87230e441c98a7894730a3c15384410f0631d251bc05914c9289e02e805f04692896427884d13e9286e6f98a1190be38041ed4a098fa627aa034c06700da08d2031c06300d208d2501ca6305da2bbc24b49ff8e0a1f4c4fa87c293f31fcc3e149f790a20d544078a6a93eb1d343a5816a904f20e453147e99c7638fc72b86690cda0d6c3f483b90c2e209c30949f3942616fa4f8ca69052627ae2658b0d0b950e4e6d283931b4d205640a85d68c1f206c2eb43919b4e0e446d242b38c1e0aca4f2ca69109a213c4f1816b0e96172a4f0ca690e9a27824f1c84d0399212645c8451909211424f0ca690fe617324efc05714c9157e537855915ba157a492ca65032e24924eeca690fda1f242e649db8e16268a4ecc8fd11e1275e0df8a93037927563258a6693a7262c0b5884d11c927465318bcb10722f7414049cf8c661cec4c349cd830e062c0b449c39bda1e044e0c0b302d926fe1188065046d26ee5338cc50ade333c67244e789ce29924d7c84d0bad263e1d1898d8ada158a4c5c87510f205aa4c4c84d10ea239a4c3c8790ca616ba4c2ccdb19ba15743d28a7a874f0e9c4c1c2cd05fa1e9a4c0ca07106525866758cc5199d256e35f896892ab29ac0e98acb06e11e6653187dd12a51dbe3cc876f02dd254e53189030bfa173a4a8c86b129f23f4473494b829607020ffc35115920d3a0fec1fd03fe29e2496c0a100fd24ae22988ea92532174721492785ca178a492c50b04311f3e3e789c30b7d248e167816c923f2b241e849118e9e243e51689fa91ff0fd456583f28ee720bc3b948fb8fe6151a479c46b14d523be02b83ba9087299442188ed94d62994027850b06e200f41b048d9940a232a468c7cd0c821742467c17b14f1232e49c8afd127d23263a78a2b13f5231641785d69183281c4fd48bd94ca076c54a81dc9173240c473484380ae115a362c8430d8919e64728679109a0d5a45aca690a3a20ec37948a5945227ea451c5cd0a3a077a1dec3bd0a3a0bca44fc14902a6051244ec3d107aa022c166816891371304449c09307a11ae651585b883b30e6416686b903b1129635084a4910b1a5c57b869a9107240c47440878462021c11a47eb859e0d52171c39905c61ab23a2c0b502d9016602c8a6a8e6b00e40c581b68d2729bc51589f08bc329bc2f0848d0d2612522f0ca6f0ada157c2f0820905811a4e160869287970f2c56b83cc82af29940ab81e303b515fe0bc816e84fb15fc3f58e311b6a371c6d7874483a309f463b8a6518c61e0c0e88c7f1925196e2bf87348c2b15fc30a461b8fd6196a159ce310fd60aca26cc57f09b113de2bf84f687b71fac1ed44ff84fa186a277c76509fd0a5e3b28296834f09f40d384ef19f90aa63b282a88c531d94314425984fa0962438c27d03a106960d3827d0349073e13e81ce84bf069c3b2827d04be377a10fc1a704fa1d9410f447584fa069c23a44e984fa069c27442b1834e09f415845ad84fa069c2d64865834e09f42778cf6854f09f40d382a6851f09f40d3828e850309f40d38280834709f40d381a28c43002c310461f8016187a336c57f0cd90fee2bf83fa8c3315fc30c45198afe) (ReplayFast.packedGroup 6 0x2a6428a83ad08c2145c4fa8bb3171629640e68adf0dda269c0a8893109fa2dd40de896912ce04fc0e58a35043a09dc1c7831708462ee25dfc9a3135223c43da84fd171604fc35e81cd0002183c10e8317163215d45df82770846292c44a814b16ea203a5dfc25b053610e421a4bbd8f0e2df25ddcbb514d629a413f8205062609b406084310846299413d81cb0ffe09fc1d6846113ae053c0a58a4b05be0b1c5498bb9857601842918575149a203a549c35515260d4a5dbc9b310a60edc5118968976b145c5ab8bb5134621344278bb714cd16b62d684ee976f1fcc4fa868514c92ed6534817f14c9180e6c88ddd19ce33ec131878716fa375c3018de51bea1d0614b82b50cb7198449487410cb5180e2bb8d7b1bba2ed430185ff09de10f42fb8355150e20fc15d453384fe081429947a994d203643d44b2994d209fc5944bb59ba637841f48df295b729942858a6a948f1bb45234acf959e05a2505ca0b15b52ece50288c8843f087c2bb8602976317fc3014baf94fe2a325d6c3410f7129d61028a7514cd2eae5158b70975329644a84ba78bf22e9635185b48f3720ac3cd46c18e9e1b025d1c29b04f209ca5d0c4a50b692e663a68b9889bf05d452c44d594d6136c26a84df09ba149c5324b9f84fe27c25cec81b127d2e6e08282ec8f0f36445358d7b0aee1e1a5ccc653157914ce14f8532972f0cdc0dd4b95813219041194b938a32201a5c8c0dd0401103e3c0816d1bda103c6f74b8f84122dfa404cd9114d636146cc8808924324842dd4b8d82ee19f254dce671ca22a6c4034b8b8c6a1ee25c4c14b02d12d3e40f8b4e970f0a4c3e98b68970b336c1228cdc95f32be434e4b8394b22e0648d88f096ff052c0a2471194de0e8c388427b84f629a24bfc21f0c0525ee4bd897f14f52dc65b8816a84f709ec14d827296b31cec3dc45c38072170c1b283508ef31de43bb8962959f0b1418846178c2e0ee2566c8611236298251cc29304fe172a334cb59159a19a23a8c751179628e23f4cb590fd109f65668b5904f9204e3a88bcb1025196e5ac865a8c072b3430141a797961d440d3463f959a18fa1eecacd07b906965e581a484bf2b345e58751159e097a10fcbcb0ea2087a23acbcb0ea211d2274cbcb0ea213a2158cbcb056116b65e587510b5921965e5875110c90a9e5e58751054d068e5e581a288831d4422046218ea21882005c751001632b4661435b96b20d6a1dccb5907712df65668dc496f71d446554b798ea232a25bbcacd1b8d28ee04e808314751c9e0228727036d2dd614481e503792dce0e689aa96e31bb44b14b6f8872290a399c7910e652db647e88e6806300e40184b6b81b21732028c03900a1201e5ac8619100d2da60a789d7011208da49cc15112712d9e6738cb10bd52d964db870513492d8e27e81b896c31d445e582b10f0611025afc24114f117c62f8826296bb13f44d246c3936e269a05ac9b51349023605a808d02d911a63f987370d850556234828a828f05540a3814496b715f441d8a6e96b3299c7578a351d61187e3a88cab0c3d2bc666a896091df23bc53541ef83da07bc0cf424985da2bc416a4245849209140b64b57830a29923a8cc9f1942081e1038a690ea2299a5aac03f070207fa5a9c9291ca92d4617a83ce969f25cc49f4b4d8f7a1f6c4a94b4b8bee13ba019c03303fd0ace30282b2969325cc4654b4794d611ac02b8b4594d6142c180836c851f2f2c5f98839051d0a065e5828114c52d0e04c82ec968306ac4734b3f90be3672422c845109605aa59ec09904612cee4da893e847f0aec11f880e850320e41404b398caa22ea59bca4b08c22c1a59aca6b05b211a41bb489b873615b4049889b08062b241e74b338e16170258ac967162a25a2598c151126d2366534827f14d208141b948cd892e0bb45018045052606da21cc43911b1035e20788cd01ad134e201809f09a52cbe1318ce519f52cb6044816c96570e6c5934b2994d208142d38a7c95af0fbc56b83f096472c8c2dc4b2785ea0b741fa809f02d92c961e6806707a9098e567826289df2b3c2774285959e0a12313cacf0c4d086e567821a843f2b3c10f43f3872e0fbc1f98463033d2c8e58585b6964327f43de4b1d920623c22bfc6df0949035e2bf816c80a3035c02885c28acb15942b48ac0963715a42e94b1987421f2c03089c0921f21dc4874b178086016c1f74b0f80fa05b2586c08705e901861fc806107dd16062be85810b792c1e21e839708692c1653189090bfa1742581cd9f10152bf653788770b712bee3e687c28eeb33a44b0856f0ee92bde3768a6695eb12dc5038230912b15ac2e9477d912e225449b4669959e392c2a48ce519f6098c6c18d991b5e37146e88de11be628441ed8e550cd217ac2fb84ef0bfe180c30282b31c823944734861307f60d6c3be83b90b0a13dc23c8e6295e717cc0b54aef800a05ba576c0990ba12bae28e827295d309fc4df436b94d60aec1b54ae7909e2a3254bca6b06ee2a5c0e94ae194d6143c02b836c95bf1bb42e04271839a29a4532827f04e12b6e39e87d095b3145c26a89a695ab0e7c2dc481794c6205c57786cc95a72a3c5374acf9a120a4c68341cf839e31dc63f4acd9b7a0e7c6dd45178a2e29aa565c4b7140a0f4235aca6b05b20fe405983168d5f1abc35a816e8a4b12dc29285bc805b)) (q (ReplayFast.packedGroup 6 0x49c4784bb988622ee2594ca6317b629a42d38a6502fe027428b8a6716522f6428e891b17c3195451987bb0d3203f435f8b1512d61bac41684a497bf29ac15d816d05a60c5a5edc09d159a298a5ecca6904fe081413945c98c9a172257cc4a515f212a25ebc6431bca0e4c6fa8bd394a2196e7258e3b08f2196a4dcc90913722f4a5eac4410a912f4e3f08a1694b7296c5314bd1908e246c4784b8391fa2e0a5e7c4fd15b128865108852979b0bf41634bcb903e17523b4cb770ed229423cac795056907460e88b78956f2adc5bc4b7d9b622df25e4c7f308290c1618287a097830b945e047d585762a4a2f1c5e307f21f541d08694876b11ac1da4bc781ca253a018c0d5006104960f3806e816f049405b4bc5878a1bdc0b74bbf936a269a5ddc1bf02a224da5dac29313ad1d465ee8a6318c62fcc41c87508d8f1b1c2634bb380720d423dbc7f30f6d2ec61ed8e54948f1ce45234b9b9af629ac6c88577176125e64bc87bc972b2e6c2e84b6f8aea0c32274ca6518ee1e0c27448f985022f72469cc6314ca31dc3c188d290133664324441391f2211c473440b9bda37bc205841314f109b653482050912121c13646bb99fe0a122c7c8090d76103a20ac7370f9a173206bc41501ad027604e8a650a1e29aa221c58f08862efa5b5c745039a2d9e4fa87f309892d5e0e689a6938300f44e04a4399262de24fbc20116fd270e4fb8a6e8ec7159c2b143b5876a1d8a298c53109dd26ee17a83f88e7729446f9892914221fa21f0c56d07c109b6525826c8c6f18dc39d46499b5e2df2266c6490999089611286be91a70a5422048278412082c0b4405f80be01b447f473b8e761f9a404cded1bde103c209840b03f91e1e16c85e28edf0dec17d476381420fba3a2c74d1715171637589750dbe1e442e246b584662acc11a469d9496197e0a5842a8693110465d4347888217aa0dcc349068e06e22c2c4f7077316141dc465d9b0a366206bc8d301ad187e0fc869c8c0736bc5be8dd08bef197c52545c390122df22a2c821167510ae13f817f13ad109e53582d906f60c5a04eca63013a109c5b688fd11d6299c28b842a89872e14002876e8857213c42689f50fe6247448a8b8b039a29644d387c30dda1f245db4427813a298c47e8427108e239a213c09d14c623f4473809d14ca299c7258e6f08f2109c74e8bdd05022adc5bc8a6718c621c40e78b7b197e3314669877519e633fc1428d7b10be187c311862705521e0c6fe8a6b1b2215dc31c8d9d1b662ddc31f84c3088232ec2178cfb04c61e1c5be8e3b085514c66628a6717ba298c5f9834d107221942fb856f1961130e5ee828118c631dc14a4475997610ba21cc263197633ec217ccc51376333c5b3442b9bba375c1134427945629fc50289fa884333ec131438f82da0aec17d4365888232ec6674083810601fa1aec3f900c21d121a6cbdd14c62fcc41c8474844f379432c86750726294433089291caa399c3098806824f29bc5158a7f0985027628b809d108e1ff205bc12714f102761c7822708561084213842f086614c42c7809d14ca145c5ab89a3109a213c53389f50fe61a1204eca9314ca29ac1b2809d0f4210e204eca93016e298c05f88fd0a2e0d741b287a114ce027427e89a9134e213c42689e313ea2e2a04eca9306fa298c1a68045013a0aec0a7813f16ea0a4c53c85d10ace090c5ca45318b16299a21cc2090871027603085310aea0b1c4078b75029605a4041809d00fd10e61058545058e05a21c7c22714d2169c1c74227844e0e3e5698a66844f145c11388470ff90b1e16f82c6844f29945dd8a63176a29ac28b8227040e299c1c784fd1352269c4268b8b03990e3e533820b0412081c17f8a99075a118435e85c302d2000416f82c70a76197c03081f9157a07345cf813f1789089e5338bbb14c6145c11384fd1352269c427884d13c627d45c54227875a2eec5358a6517662f0c28a850516de29ac5da8a6517762ecc71d8479071e0eb4521813f0a0a145471d85c30d7a3a7417f8cf115320eb4230851718ee089c6318871039e187c5bd8bdd05022adc5bc8cbf0c46086c6bd86290aee364431c8783052a110465d8af119fe0a1442f8d9d1b662ddc31f884f109a27d409f86bd05fe0eb42308a631c9637747378575146a3314667843903ca2dd40dc814b0cba0c5c19b89c3104e10d432186030bd611d46588bf30f9a1d8a113c4bf0d6a159c0b6843900c22dd416f835d0296089c0b48355013a108c03f4a43978e318c43881cf0c3e2dec5ee8281156e2de465f8623071e33c410d8d7b0c5229ac2bb8a650f062eec28b89a318ee0a542208cbb15e233fc142885f0c622ed409f85c30d7a2ecc74e847905fe2a6428a8505075a11845318e4b1bba39bc2ba8a35198a333c52181e516ea06e40a58b6b066e270c6c88827086a36746d98b770c7e190c30185eb08ea32c45f987cd0e6e1d8a5e3c56d097d2f1635a816c96df0a241488b6e978715d42b384be96df0bfc5b74bc180c20aea5b5cbc116d6183a5e0c70d0cba0c5a5b5c21d062d290e17f8a428ec71fcc5b5465d843a0b7c3b18b70887310e444a865c977f0a4444a4a438872225452145c385fe170c01c8bb988460d321c7ca651776298c5da8a6b040a09fc54c85150a0a0eb423088fd0a2e0bfc5338bbf109a213c17f820504fe) (ReplayFast.packedGroup 6 0x143c2828e6f0f26392c42389e30e9636446bd8adf134e15dc63b8c7f14861dd431486391c7611e4498827b146205ec23a88d3183505ee142885f1b3a092c4d989ad084233c42c88bdd0502234c2f5817b0be1092e6d98d830c7e305a0bdc24b02f62612457c63111c61f7a44acce505091e7e3cf8aef048921be3768adf126225b226ec63110da1f7c26e8517018204e40e68c1d14cd137626e809c8fbf18c428b80c114ca29ac28589db0f2721a443681cd18311dc627e89a8899f1e4c26747698ace2dba36fc96b1602259a318cbe9013913565338a3313e5027604e886117dd09c66ce8768813b135413885170182027431884fd10da278c4d3463189aa09c427e8517135115ae51987f317c222bc5b8896312d603e460143918f5e268a19bc0eb0dbe1dc213eca630bf61a8c2e7427194ca299c531827117de21bc26a8517018221ac434886d039a29ac28785050a2a268c4278a59134e27d43768adf02a224c44b48a31146a27d43f98b670f861a1410287c916ea12fc5e18bb70ad6233a0f9c1f314cd09ee376896884e329bc43589c314cd072e537874f145616f2060ca650182143c53540c194ca1e0c63187df11f214445218a67198a21c40e78cbf19a61dd4005862319e61aec1548e4b04e229a40bf80c10b4a169c5f58e6f1bfa21ac430886d179e3a746ee86bd1346161c23c8c1d10a235ec6588a6b1b22217c65c8a990aee367466786311b6618fc71d82271012360c210847519ca1d445c2846b084d030653487df040a09fc532878318c623e42888a4314ce331443881cf197e334c3ba800b0c4633cc35d82a91c9609c40bf8c7717b229f413d82950182072c71d844117de11e423a886f10d621842108e9d1bba29dc5e184d51cde2efc4d38d7b09fa360c0dd8b031b3e2b6c31585130c7e0cdc13e8dfd11c6268a19bcda507220cdc44a4c1d948e29644d14c159b6618fa3efca6f10d61f7a601c6eb12e62be256dcbdd14c62fcc1a68839169615bc27747df95b6049a138c27109ba39bc6798a6914ca1e0c6318871039e002c5f7886110d637745378e9d18ee169c47c8c7f1bfa234c5218cbb08ea32fc66a896108420a143118a77055238ec5358d910a1e15dc6ce8e4b0c6236cc23c863f0ffe089c6bd8c1484e32fbc436886914d221ac537820504e221bc5e18a6502fe2f6414d80c1183a1f7c47184430862108c3fe8a93101e29aa3efcbef10d629bc53487df0afa30223efcdfd17de21ac4308a651c7633cc3c18c63180614445218a67198a21c40e78cbf19a61dd435d88d308ea108453b8e9d1bba3074737800b0c460aa4725847914d615dc31887df1b0635ec42387fc8fbf2c0c6cf863f0fbe09f260fc1e313ad3076532850b14d5306e5ee8280983329644d148579042215a187c30f058d2ece1818bb28e7738ec5bd8de50cae0e4c39d4c179012089a60acd83101329ac6c8857710110a66534827f040229f20f0c29903c1304e3e687c2982312342458a691496236215acdf30569303e1cd871c981b1f241764c0794ee36723b4cdb30ed124b6162892c959f12545674741923a2ad2362c6c502d50ba651482e90e812ffe14b8bfe980b2814464446d980e11b46024a39947208c25e9c39317a52aae534818d11b22aac5ec4c0b896e28142af4c09840a0d8a5f7cadb17dd1dc639b87330ee10abe25b8a050ab10a3614682ae98070a045ee4c01807212525ffc2b50cb50d8e1cd836297fb246c5f046af980e1abc60244af895e128c2ab4bfb95c615625fcc2ff1479083e01883a7041d2fde6d98b7a97e30eb45f8474187460d8a373cde70c161d0236ac74b0daa1b9c5994bf58e6e2bea5f8c57d0aad2fbe0938a650a1e29aa5f6c17f17b114ce0bf853297d313745f44beb89ba2fa2113cbe7044d2d7e6f38df489df32c466284ee847f246c475423d847e08f4407424b99b633741258b5e97d329ac093850f14c92f1e51689fa8e77374439d490f94fe243a5d6cacd14c52dde07380cb175920ce06780e910651b063e986c08c4f032c5e342a98c4e0aa210dc21b055118a6313862886b7086c314429986b60a62146c35b051918fe5bb863e97cf2ddc6eb4b7b96ee375212cc25916f5073e0e78b7a850b34041424b79992a2de25f2ca3514cd2cde17f8b369633246c58c4b6796ce29a220ac41514d12f6e20a8a688f6f1edc5344bc3978629ba1f0c3e114dd2f2620a8a68974f2e9c531472789fa1c9a545c0cb151529260778a48951f2a3c5374a178fc2285a5accbc914d118de4368636888713ec2214ad98c662d62124c24914c51b3e27e8ad884af1d2c37686ce847728dc11d418b843a095a046c06d011900c60c580308e8337d46f9874093e71bb447d497b92f6397a47dca670caa23ea2e3c9750dd22c52185c47b0b8e0eda028c30b00a1242e06980838136020a432c90b13e506060c0817d02d113be43284ee8e7737d46f0873a90c7218c0e641278a2e049c5ed809d10c6268c0e68a631732299a028c18100a12f6e5338a63024e027428b8be517b6269a5f2ca631732278a5f1c7d70f920eda50bc90b142d2f6e427884d173227d452c8adf0dda24c458a4b978e6e1f0a19ac335172d098e67285f0834f069c13148d191a2298a594c9b5104224da39cc91b11d5177653386ed0e721772093c09d1652298c533891b11fa)))) (q (q (ReplayFast.packedGroup 6 0x298c3198a5880ef01dc31a8a5880ef01d4039807702ea299404c842d11c6108c52c810b0d6e0f441e68231046613040588283049a146c54c851503de077a28dc1dd005e2cb221dc2af149605d406d8a65032a298c04c842d11c610cc214842310a22964535810b0c6a1adc53a871d07a2146c53a843a8a370c3c1c0889f05e910ee1ef85630b7228ac533430f94d60c5c54c8376855f10b4211843b14d610b44718433055e10a406e80db14c618d404a800111c2236c428851f14b21b644db8a630c7a131c3be86bf174e1f8c3ed830f092a269c28b89cb06ee0e0c185430f951e299a157ca7514c618d44db82af0a360b44187443b8b66000404c88e301220f3425b843b0916041c533443b909e10ea2d9ca6b059a0c3a21dc9b7013231742db85b3021610ec28f893d1286269a638ca4b02ea29623d3c2cd0f4d31be4db837498db1f8c2df46e797361b9a635ca6b10a218c2510ca2112d531a60a886db046d2e4e7318e9b17252a6e71d8a9a886f10fc21b8ac08f030b441e6441b9bde1e0420d4a9b9c7e2a6a326c4a502de193434d4c2d8fa62e1c6164c678e86281c2de4c65859e1fac0598a849537392c23c8a9a98c30b341e648ad94d207343a788ac9127013c17945d394ca0a7c27245938b26174a016c67d02da00b4179441d8ae210744494c5f840214aa62ec56d07460f32017c1dd005e0862584c4cb1612131262dcab903ad3166049840307a1043e47d810d021e071c10c4c5794d6143c02b8c1b15c1315659289c107a9314e537883d90ee20f2529ca5302d1314635c8a66989f1b84503893c989b08741b64c4b857608f404986b49893299c3b5873703e5311e1f48df487a70e6416683d2988b12dc2b685bc988729ac1d080bb15320c5a620c5b505aa173c04c8453079920ee28e829f14d220ec26248c7840a15b404348c39186231c53d4c3f9032231261ec7550fcd30ee53189030f812fa622983551206298a178ca6f0e7a28ac17840ab81561faa26cc61109b123065f4842085a71d0c4604053952e0dc4026805302da0b4c0b44033859600cc0b44c3985a20f2a22ac03d08a930de532816d0cfa01f445e47598eb229ac2858a64985305a404583ce8b97024c2e586b493df21ac53047598b4a168c4f78c290a9614a429b854d186e16945348c390eb21d5c52c4c398b4a26843db8a66986f29ac54684f5060229940c18c3314ce20dc33d86bd16d205b4513806911fd30d622982f5079e0f54049892298670dec16c80bb11d2114c3f54c2585ea178a51cc9bf0cf927be42389ee823f054408f8a3893df168c4f788b914c527be2d289ef184a2204534887f039930c61ff82d90f9530be385870d063130b635e816c80cb01942e54c2b8806019c1e84c298b4a29a43a18a63017e1c2c3868a67184f0c645584c258f6e299a452ca0710ee2292611cbe312c930860a5823d046d30765358517042a0db460dcad106dd146e28d8a58982f05a4602c2cd058f0c1c163431189160c42601c09300d20f5a5a0c17f14c9019e033805d07e9293e52c8b40923f05a41838195149d0f3e48f83ce8b9701b448f85ca938713fc5328c7718fe270a5f7ccb914ce33543ba4883908e220a361ca630c8223f417645cb80da01941e741a183421b0a128c293040e09442e54beb88c20b940304be9850213fc63f8a4308e9201e7338613100d2f464db89a4979f1ef4554497b92f639725dfc8ff14d52ede53783190b651b9e5bd86450dcd07de00682c1011601fa0f8cc89191629940fb81f08d7329bc3a786b897431d3c2dc4b97873e0e5c4734b8194de21dc25e4b73920621dc5e84b6f94de28a457e4b138a3e26aa220ca6f0b4a1c720d3c28109fe31fc5218295088211d46588cc5034d1f9627a87e48de7081c10286f284870c041214a9d90c22e02498c7f3172d15862b9856086f301541bc48bb8fe61d3c53e45d5894a280a1d5c3ab061d11f61bd847c867f26dc2ea424394ce0cfc12b87f314c61f4c5d38705136e1f0c121874d11750cfe5338705067d225e4358c048d970f74321433f94c61f4c5d388fd04ae1fcc23086cb0d7e142c3e1874d136e090c52c833e8e5f271443246dd8db224da11ec37b070208f2304c7f30e9a1bca2eac6dd12ea131a14dc29b0e5d090e365893106e908f6121823c88fb0b641bb433f898e1b6436e8a630fa62e9c40b837502de2c4c40a8a670e8a1b8c0b585f308fa0cfc54e8609112e0e0c10e85d486eb1afc49e8b4f06e92c0653187d317412bbe34b811b044929f63e987c2946b065c2d484ea83e307c40b64a31809e0dc221ac21d0bad091e0b682bb009e0de20cdc19b0869090e123824302d927ce10486d693871e0c52149858dca11ec31e8a0291771f4c3828b6d0f861d2c52c42d78caa0b5c4168a331175259e52c88f09263298c47e81ab111a17cc19f45ab840e08142d540a9815202bc0e945ef8bde05aa47cc57b14f108964b789710449233e2bd8154915f28dc02b869484e3196c42f82708fbf08740e94793815202bc05d463189ea149a28dc6d9126d13763f9851a895f013c1c08954886b064c0b4424b88c210d20bdc9b516e5030672584ae817f1f342e5409d98c621c40e7800b0a2e299c6628a650f06030404e80bf0c621f7c26e8cb1197a334c31188af1bfa21ac430886d14de3a746ee8a6b0a16) (q (ReplayFast.packedGroup 6 0xeb456a49af94d611ac1728ae09293392c4a4480d901a05b2495c43d1255261671d8de70cb2311c5e94961872e3162456c207115923e62568218888b28a42228b0b0b71236e0e38924918328441f48df2915b154c2dc45e98a3a0a7c2f4489f94de2fec25f486784c2094c11a4857896e27ea3f3c9090bfa271c42b476584fe1d92059ca6b05b20c3c05987e387ee299c0fc87f306351db607480e502a21db2323c6330491118e231828a897b15d447c433b94de0cec25e463594c623f431a85d48c5f18bc32385ae8f5b008400d839f05ea23fa2b5c1390ad5096612c8c89039e21c46318abf191510ce3e68c2c80a7014c535412993c610ca08fc129023d1e9e4308b828f471d3c553479f98be29a23bdc7cd170d0a9e15388c0866f03cc19b477190ee2f1a163c2c714c507de10581f688fb11f453546098c1229a23b4c76914dd02fe05f8a688c630c04318474189ea1dc2257c4af14d51cbe3fb87408e273024537436386c629ba37acbf114dd1b9e5728c108da31fcc5fa460d94962eb21e3ca6f078e155a2f4cb0914d10ece4408c3c86230ecc18845e593d629a22e8c7e30e5d16ce3d1879e8b13219c5cc456190fe26ba20dc41b1bd9156603484e181260f3a222ca5714dd07c6012802103e110ce38681cd0e1606ac30744078fe6299a1f1c2cf07fe2a121d5c6d118761c82004c91d13960022163c6a5181907d64e486f482fb1bf4390403586ee00d41b64049809229bc471817d14fe299a0e2ca6f145613820beca6f0b7228ac533404994ce0714531817d109a29a442789f514d623844718049041207d4534842d07560b3416343ab8b121f9c32787f3071a17320fac9e316cd05f653381c514ca2134534884f13ea29ac0fa856d14c601dc470842d11c610cc214842310a21c441d583e300ae101c0a5817d18b2109c33e8bb513c1101e216858902e60b3416343e394d2111c3f3864f0fe60e321d5c84d11590e56014816883eb21340e28a6311c607d40e28a6914c6238c3a28a6683eb29645338a69019a2daa0e2ca63085a108c06e80db038a0eac04c863303ea08141ca43ab94b205d460b8a6a838b29ac0e28a5902ea292c16683aa872b09fc166856d0cee292a0fac0990c6a31720e2c1c50c9e299a0e2c43311c6071453385af040e2ddc5f841c594c6036421988db11c2238c2d780db00ee21442168a6b03ea0f8c4e684070d421a8c5258395040e10a435f84450a2e264449e8a6502a205140e38965189a071434e444594c6036421988db11c2238c2d780db085a29ac0fa83e3139a101c35186a10d7e292c4b481c7171d101e10382ed0d320a4c3d68aea87c70b341d54395840e12dc4f4855886eb281c36442b985061582157c19f150909364e28a0118d902c671d80b083eb081c5f289ed0aad04665d08a6e80ef299c1268a6311c6236c03b811914061a8c3508a6703ea10b421982af00ee04645338a6b085a238c21988510e3a1e9c61e8c70855f1afc38e8c3d145609ec52c424d94d21c1415741f593360464216843303ea299c38e82ae83eb266c03b88e314ce30f453f8a59080e1bb208cc24d03ea01dc06d80dd0232238c15c8a2b14cd0ae615c84950b7229fc53342b9909a26dc4d3851f187a299a126ca690e0a0abc53341f59322298c46d807714061a94353811911c6272c4e4819518da0e544fd8a7f14cd06860bc8444825704ac535419594022c82095cbc105ca0dda08cca6b108e15dc6c88d7b109a01dc21688db11c610cc214842310a229bc2d98a6919e6274406e80db01b213fc5318bdd14061a0c24a8bf3039e20e435086a70d4639bc352800b136e227c10381190a3a04ac28b89cb1392299463b89c316c232fc65d862319aa25841ad86bb0c72217c6ce8db30c7e065438a8374832b29bc2b68dcb14ca1a8435183e30d7e38ec7258cf31d3a29ac6bd8195040e12fc5f282d1164a068409d89650ef6299a0d0ca650d4a29ac252882502f220a415d82b9061e179410e877b12c9065649d86e1196211d421083e9095e299c6628d83098617ac4048b4b0dcd04ae5318a030d461a8435f89a703421c4c139893d098e24ec14984b705a2174425f8b250bd22f941a9896b057604ec0fa411994de16cc53480db01ba26dc3418a6301b2236c03b8a030d461a8435f849514d6211c426884f11c210b447184330852108c42882070256081c53780db01ba26dc3418a6301b2280c35186a10d7e125421684330852046434a8a370c1a036c5318a6b0a2e0db41b88a65012a292c0ca807300ea158c0ed824d14ce2b642b68aa28c1b269c11d860d03f61c4c49e84c7127612dc41284bf02762f944b5412b8a3e29644d38175025204ac5328517149624f4263893b0122025425b8b25061e0db425f82bb146e2f940bc8965027612a244fc9b7109a227c4c286d914b21f9c53349859336261456f8a66930b29643f38a66913f269c28f87e714cd1c5650687148dcf37443734715942629ea389c7130e2a17423bec029092919d628b89a68b6716cc3f98a668b67298c426884f13fe299a2b1c36d0432025403a8a4a8983025403a816888772614531407780ee29a438282af14cd0f3615d830e81fb03f40b742af94d227ac3e98a628217146c4768b0e8163377433a879717fd01de53582af149610ec0ba80db14ca0654531807702ea) (ReplayFast.packedGroup 6 0x9c11b808900fa2a9c53542e9920e0ba211dc13f004a00740bc84c702a208ec26386d902f212dc5a7893f14ce2c0440d858915e508ee11b824501120d44533816f146608ec535413f89fa26dc09f458782f203b435185870fe6299a2c3caf9146e03ec0ea8b010b6a145c09f87af09fa269a1a8c63d0b910ba65f18865076d0aae0f3842a815301d404b4091985a0984129856d074602a44df80731496024421e8c028153036c06e868304d20984174826504b602a40028a45055605b2054c43114d60d4433885870a2e0d441d18c2d0ada298c05489b501b60374134826105d2125432640a9894a02a42fd80db01ba12543d78c548ce310f416782bb15250aae0e382aa8bf7298c2528c2d04c2094c1248c41013219c42fd823102de1b3401340a981b20984129809101521e4c5258a3700e62cf4604464d94ce2e0c3f98655025a1ed43a588451349161e1a880db01ba1a0c1d1856d092a161c4ba8b150dd6299a2c3c0db14c6099412984a50c9a30b413082530b0e092404c823102a2009c4538b288c9b0b3c3268851012e26a41c880730e4e3102326ca6b087a0aec1678a928b0f1ebc2c3435181b60374341826904c20ba424a8a6504ca096c0b680030dd2292c04b809506a2071c535804f0e1e19342e3896886a3096c132835114c91c3e28b82f308aa074a2e3c0d914c6171c35f464d8f661932374c07506a1193664189a68b8f246c38f435194d6079c55342ab905a25cc4b58517005d029e0a787d4804f01cc5328c2d04ca098412d825312360aac01380d901a2042408181110c36025c05380950b8e15b405e830f06a229aa2e3ca6f10ee19e45c04027804e29bc41e8a6686a30d5415d40bd80d2024c03280bc8557246c5318b731106211c53780dd01b6292c58e8495000221e411ac1cd18a9009e0398a65185a0994130825b04a615b40138423085a10a45258091012a300c535835517f5009e616856d04c2094c1cd855904c2246c013892b073615b41348a6308a61ce444f8a6b097e2f9443c8c5d14b2213c4288989039a2b240a88a6504ca096c3268a6b0006007c641804f070219f411a891b12ea25cc35f84a50e3e1eac17986cf06a108d649d8235047605bc37482ab0b8d1936387856d0736098413484bf17ca227c531864d0d4627e4533464d94d6246c5318a650c9a1a844fc8a668c9b1afc0b781790dd2171c15d89651666145c45887b10c991c3e002835502d9193645787de8557259428b87de847729140e38aa6846b246c07780f10c9a209441482ab0475009e616856d02a2298c532826504c2094c013817300b6010434888c7046a0f3c16882cf00ca05b40018c8312761c3c385805b04d209846408a6304d209841f3805b123612fc53384070caa0d0c4f64c818e720f9c25f470f923629646428c5c804f30b40398a6314ca0994130825b04a6025c64381710052009c1cd86510ada32041678a6b0ab21c3a640cc0306a632045354c8780e6025c616856d04ca098412d8253058205a40488c0314d60d543ea4c8592421bec35f87ef0e3d320e27e89b70d791c3e38786cf19051c3e640834e8ca3246c3d987b50e16274c4c586510e1e0e1c11f4c838cfa0bca640c355057531f6429858298f70d5411c807d01122a9a63cc9b30fae241450085be98eb27f40c74c7380e608da48bc6a7122e1a62510c7c917c62882616cc2d0e6e299a638ca370a2e0862636c9a30a2e086262fc93f15fe24ea510ca21134d305e6c18c1698bb23a458f88e6985b30b45314c55908e26d44d24c4d8da2299a45fc91b117e274a61fc70b148d30b6616891b117e299c368870b0e1a274a52fca5917be297a616c0d9187e30b43688a66987f27e45334c2d96de22fc2168423185a0994129870b0e1a1c144f181cd0f4e262c40a8001118a30fc2528a4b05a205e40398a930ada31544eb4c47859e2a4a490ca2f0fee272c490457f94322d3c2bf84c6987b28dc2b147218d421a8c3de8a0f0e412a7e28b8a9e985b2144218891b11ca21e443a81cd0da2299a4c2c985182f20246e84c119582275a606c783034d302612487ab0d2d2ffe5c285f097f729ac17f83cc8a4b2f942924bf5812a0db25f8c70514f92f4e0148954812f025c0158168957f0bd41e749bd937a2afa5e3c90311722c7c4744bc194de09a4130857d0736155a45cc84711712ed604c898714cd1ce643b873886ab020403c8aa686a30d542298351008a173a5d6c8e911d6220452c4ba194ca079c44948bf8c661c3a2e4c6a1117e1722498c46114d503de53188fd0f9a2344498863701ee2e663858a4e95db2bb41184b8d85be310a5c3c2d1127d070e42781c29707194453387f314661d340964b6198ee29945318bdd10722d82300c5fb0c0205bc5c68bba96d7145c4aa40b5908e02d25a8c4f503c606ea596c68713ad2c865328687154d2aae53485a51555141e011802514d60c0415d82db0a0e2a5a585ce4b09692bae13f81b49087210c5354abf908e29d2553ca6503ba2a640ef4a758e0a2692516ca2d14af21344d44a2d8a3e269a4fcc65512361fcc34c49ed8e9e27e24f5c87f11020c6428f88228193167446740c78192031c28188ce93d32f9451683c693c3262c61f4271850a09c204dc08716a102162be839b05b901fe042809b00fd271e002867c8a5312dc29485bc938b))) (q (q (ReplayFast.packedGroup 6 0xe56622874f14cd0b8e39a8a6b00e21e3433c88e510a20e54174845304a609a435b8a4d04c2096c3d58a0705c60ba4132825b0dfe299a3b6c8eb11d20e7c09c888110a21ab40e6884f06ae298c318876d0d82299a3b6ca59109e21443b68991101a299a3b6c175134e145c5338a2b0dda1b4456f8c450eda047c4eb804115462f4c0b4480d945621ba3fbc5170a160e223eac70514ce1fec4f646d7954e01f411b439594ce1b0453142e38a1e1be417186d7095e055461a8c4b00b60e5420446ff88a628ac35c839b07c6316461a867d095e2a9c28b86fe8f572324533478d90d623ac47e8a628e6b09a4393cc0f14dd1c4635f816f103a2cea038c07114c609a4130804911fa23c4435871080e31c9c535826905fe0364013826504c2094c1cb86ad14961c441cb8a6308c201c417282d914ce05d43f98a2b0f76052c0a289d7038e19f4326896512e61afc254860706321ae4558889a80e31cd40e38071165a1f8a39ac14b02891ab616f86ac8e4f09a4130871114c61b0453345e7873e0ba435e8c35096e15b40e58a6684e33a6c23a82708bb721b45c5456b8fda1bec474455f86ae16e2013c02714cd11162228a6e89ef0d5411b44519b2229dc6ce862b10160f745bd8de50cb20e4c3308df514a224a472a8e670c260fec14683b909ee398c7288e3f142237cc60b8de0836b24e4465893f09fa06d2170c4fd09ea269a161ca6b05c22b82096c56b14c903f63eb8864804f29ac2af826104d2009c4f4812d15fa034406a80fd04ca096c1d385c902d104b6531855f04c209a401389e911f6071c32a87f304ca246c5bf812d01fa009c06e82c3149504b622887c306861ce4096411d94c604740b7412d81fa29bc1348261004e15f41e3410f93be236a07eca6301fa0984134802713d2096c132855f1236043c4b58a6b043a1fcc47d81c715fa2f8406a80d1171e186c16083070d59043e47d81c70a2e31c408784dc81fb0984134802713d2157c096897301fa1c9c06c8a6304c209a401389e90abe21dc63c8857123623ac47b85db0fda1fd41db45db81b221dc47588e50abe22941308269004e27a42ed89cb0bcd176e53188f704c209a401389e90abe1bec5f187c313c6194c4c385db01321e7443347278abe0984134802713d22bf41cd871c81fb1fcc32a85db0caa1fcc07e470f8e0a1f0a374cc7112d5047648187c081fb27e448d811d01f9157e013826904c21d3c537856d0abd1946375864d92ea259231ec8fd0b12296462e45c994ca171e02b8586825b0984134802714ce19543f989e9025a1d3c537839b0e39161e53281590ad7143c10c451b8fe61e3226fc57314990b0e161898288a31c34328436982d611444f04367946e071c492423f937e146c11b423b895e30d2019c2e905560aec01940b997e62d8205bc4d716b9024653582bb0a1e28c4406403392462a4a013c02714de20f4533402794c6024411f870d0ca22994013809114c608fc53585050a2a161c31e85c704760aec3d784db0a2e1ba4616856d0b9200cc134826504c2094c2b58453149a2a4c428809706d20d9c4d480730cbe08dc11887270cfa02e404c82d5158202dc26f456b94ca024411f870d0e16262c53585870c7a171c15d87b5185a15b413082531312317447581cd10a2310c04a861b00e62ed411844df882e11fa11fc02709b6145c374856d0c7a17242e380330b0e298c048823b14ca099436789a30d7a2144535816d05762a643f58bb3047e15ac11f8a63012208ec01384db0a2e268c42886cf0b0e18f42e38a6b057607fc0228265185a00cc53286bd02da1fac2298a9909be15b413082530742244c48c8c4317be087430d8a2100e62bb22b5c92b10f211ac52f423f94c6024411d80270d9e136c28b89a310a2161c31e85c714d60aec132803314ca1af40b687eb08a6137c11f88790ad6299a26fc02714ca143c53540278ada18f42e485c70066161c53284df0d0600ac0148027055605b40e98a6a89bf30b42b6863d0b92372c658862117ba0a0427f81cf197a188c5318091047635ec0198ab717de18a4532878318c637f413482530c9a21dc74e870f0122193443c86e90ada18f42e485c70b0e298c11d8a6514d60aec3388a93152e114c04a8c5d09be186a387cbf30ea220e40138475050a217c63b81a71b06367c581862b0c7e2dec38784d70e69074e15d82db03a51cd639a84948e1f39bc4c246e98c7a171c0198a65059e19f4013842a8c9b18f42e3858714c6024411d826504b629ac15d864d10a2246c472464d8c9a0b3c5d0816c8c9b246c3264671812e01d4132825b00ae0862326c92b152518f65318091159900ce0198a63109e21341a88a668bf701d410c45c9985a09841298041004e08c22e3cc2d0ada09841298027137d13062608a9e80671c144db858714c6024411d8c2d04c2094c62e89a508a623f427184d7091612342b68a6b0736009c63289bf046205b415d80410065161e5328c2d04ca096c129813f05d21c142c38a6514c60ba4426884f06a2299a2c3c9a509b6231c020877d03a90d463f989fe85d30094010814f0cfa10aa11dc847178d0246616826504c2094c048856d16d230b4130856d04a60994048825b06a2298c3e9825304ca30b45328091027e036c06e868301b21254130825b0b0e08ec2e386bf0fee1fbc17486cc86a3) (ReplayFast.packedGroup 6 0x25cc4b281c703ba29946388a6b075a089c34a81f90d0e23fa113c2250a2e009c12d803d14de29ac0648071021e036406d80dd0d06298c1d6826904ca094c291857514ce19443f9822712e625940e386e9110a1a5435481f904320774532843d08c21a1c1fb835f149a11fc56042278fe6145c53180d904ca096c25284a90b8201d4638422584b601c401e8a6f021e036406d80dd0d06298c5328495075a09944b5896312ea25cc0e384a504e2148c2ba857b15ee299c3f98225155222143278a6b01f62a9c1138687086e29641e88391154109c6531810f00e2036c01e8a6f01ba1a0c4b5897512e612944b181c704b6098401380d914ca0eb41328a410eda28dc0ef8219071207e449883f514d61454138438994c625d44b984a501b22aa453342718ad207ba113ca63094a16d452c8390844b1eec0e1c6bf0dbd067653187cd075623f446886410d861bf45ca80450d7e06d42bf82d109fa2ee2098cd831606367c315863f1cde11e44048226821f2f9401e82690e25041642387fc814b26dc05240f982c21aac11240b781b21db201ec03d1456299a01ec13112e625d4532807104ca096c01e84a3095a298c10c8a6b00ae12941d8403d94c601c4098803d12c6071c07c80b712e625d4532802704ca096c08280f900e204c401e825b01b22394239887f039a29ac08789a2820b12943b68a370432077c26d81e703c6268c4d489db0f661ed4386892f0d322ab44fd85bd03f22714420852d020a1184535410589761bfa07cc071026200f4532826504c2096c129885101f229ac426884f06ae06740828a67135e298c5d5841112c6039444086bf021e071461388eb0d66000c08d855107110416098897312ea01c4132825b020a070c1d84105826225cc4ba80f91b22274403880b7108e29ac6bd803d12ee009c134826504b6258c53181c7154e31dc12c800b138632fc31185771bfa29946ee8e3b094a27bc3b68dcb06ce0fa4737811b11a62c8465d8af10c5218e41ee8643072609c42968551079e23fc02e81050cf90e265b48c3483871294531411b936e0e2207cc13112ea03644b98a63094a036c06e8071016e00f4532802704ca096c5358461085a108c08d852d0d06258c07c81c718560f8c0e143b1894612b410c8a370ed9070e33e8aa681f31a0c4b1876d01f2070c3a78a66838728144fd88410dda299a05bc0b700e204c401e853d14ca0994250842d0846046c35883e305d21d0435e82f502da299c0498acb0395046e471884d109e157a05bc071026200f425389630a7a096c2b5888110fe29ac05b884f1756299a082c2d90eed02de2b5887f110207340e38a651356268c4978367124a16f402b810480a7211c0bd403d92ea25cc28b811b00ea014c29e83b10ad621fc44081cd04ca096c53281c305e607542508a6b016e128415d8093007a0bd41cf83cf096e072c53340b792aa214427188e9016e2d942f3456b8cf216e20e1ca6b146e015c0e143b194c612942e08a6680a729ac28b826504b62e84533825304c209940138a630b0221fc44081cd073e0ec44e58c7908f6046c03a851712e225bc3a785c100a6291c6098a590ad5014e3a78a6b188a12ac17a8c3511fe23a40fc8043144e2f3c15d846b10a2014a37fc2f502da019c1e745c194d6099412d80db01b2118418a8c3d110916061d882d314ce1d3c35c86b30aa224ac1f18c5902da12ae3ea8b688763225c533419d940a21ac39a411b94d6272c28b896f14ca009c134826504b631c40ee8219153e046c12d8265153e145c63889cb0762298c29e86fe8237070c0aa876d0f5a22bc08d81f9044a299c0ce8a0111920e7c0f788fe838714f45318947139625cc4b78975095229c42c087b30f621bec44085bd11d224d42e08a58820b1ec43da86790eae046c34b83190d7e04140e1413180e2099412d813109560364406896512da128c25384ad1392272c63883b0901b28ac53344ab8262203412d826500e229ac28b8ba11396272409884ab1456299a255c965095a298c6388a9f0eda065439a839f110221fc0e684ab0e9e299a255c25b04ca12b40968029004e298c25584a704c2094c2de868314ce313402087f30bc631ec17a480d92da28ac533478d85ea1dde167876e8e6b19e44fd43c790d60f1a054ca65005e02a4257413194c601c439a8131004e0994130825b04a629ac53381c7154e299436f86ed094612ac09687f3005e28dc02b88af0f1a07e432784b7140e1b0456b8a5916d22a946124131838e009c132825b0a2e27244e58a9f12b231c4535876d07621eb434a81f914ce1bb4327877714b223944748aad073e1c3447f89ed080a31d409847ad8fe6299a3c6c69503f2299c37588c909521eb44e343b194d6096c13281dd14ca009c53183b10f1a1fcc533478d8d2a07e434388fe8edb101c34b43b18aa20ec42c04735838e01c4132825b17ca14f4253896b1392272c54f8c7114c61bfe5f286ff0b7a06544428a668dff1d3c53345818b6e16e40ca87b10d2d0f1e47e88ea872b23dc475407180e22992171cb5b0b01050e2be898c813f29bc2be83c680e329ac038826904ca098412987350eda01c4229802714d61cd43c6826904ca18c4171839f11ae220443f83e316ca073417489a5134626cc4d68c83186a0bd40b6839517ca050c53388ff143e07e404f8bcf14c5)) (q (ReplayFast.packedGroup 6 0x265c07a81dc819324ec0a88aff047e08dc4df8b0e805b25cc0028a65169224fc49c82e9132e266401680f50da2226a054ca6f04d2037406d84950c6100de3f987bb0f9a2994535850b019212940b784a9187628dc07d8361168a24940ea82d5060200dc22d80990aca0f3a03dc39b14dd00ce537839b01c600cc03d851714de299401e821d087a02a44db8705134d02a653584610ada316405440e3910635ec4e88dfd0066372c013809f1bba09a407141ed8ada0ba46418c3483bb30d447440a985d22fea019c07b0a2e027c5378a65007a0874134826104a600cc05484b7114e284c4478899114212fc1638be514ce1d1453582ff08c20c3c4b3872f07060c2c13d40a98a2e0984129843108520674052830f14d60ba428a856d0886312a03dc1dd00f627444418d7b1bfa009c0548dcb013e377413480e283d715144a288470ff90776134872681c731dc12c800b138632fc31183e91cde3a7471d8a67198a1fcc669877514d6364431485770c720f7432183930cb629446fa8de516f636cc6ce885f050a11d446987d3136e1c3c53a82570e9a296203dc26904c201ec06c8a6f14ca00f410e802704d2099412d85230ad2118c21483f907de07bc0fc82f3146e1a543f98a6680f712fc5f28a67004e29ac23087f314ca00f410e826504c2096c129843106da00d445781f90c9e0fdc1ff82f502f20d54071882b039a1b4403d823e8153299c129826114ca00cc3f980db14ca00f410e802704ca098412d8253015228640ce40a994de29942b68a6b0152118417f836d115e07e41fb83c1161900ce537806d110603d42b6885114d62bdc5338c3f04ae1d2c5998151023e26fc1e1803281c703643f9826504b6129425485c1146e17ea04fca6f14ca00f410e802704d20994130825b0afa027c0718489094612b451b802903ba0b1453387f30d0e178a0efc851135d05963e687a302c718cc1d9416196ca28945f8414d8766193c1c6411394b230ca088c86d0e89043e65d842e821b3794058410998ee29946318c0c81c7128c47c40b78d72095c45d8703063101c62278a8280cf2994535846b00ae0db42fd8096806f10041ff83fd080607b40f7845505ea127c2278037069d00f6533825b04ca01c401e8a6f021e02dc03380e30fe625cc291853915c625944b58a65038e1bb428b8a9f18e2077434a864f14b223a407a8453000a316433e40e384d209841b140c191e63072036c0f511fa213c0d588ea80d7071c256896480cf043c01e8a6f00e2099412d806b01c625d4060814d02c21fbc07c8a6700ce148c29c8ae302c601b453287ef004e0994130825b04a60434084811114c6077c3e481eb03c6079c00381650f1e1e74639861a80db2bbc34c8c7113aa193c3bc89630d7e1bb407f8a590722001a033c25b04c2009c01e8a6f00d6038c06087ef029a03e4533807104ca094c089810d02120444531839b0f9212ec1f783f514ca077c04a861b00e607ac33e800700ce01b43c782388227096c01e8a6f00d6038c06087ef029a03e4533816112ea043c038826515de1a64325864f0d7e058c1d8860701fe31c43bc8b71000e21341c840e394ce00f4537806b04b6099408780e3153e31c43b6807102262b8c32884a514c5044e12d826514ca01ac01e8a6f021e038c6388a9f0fe61a540fc8517004e29ac0ee839b0449038e038826504b625ac4b68489090e298c30d83b114ce1bac25240c1816e01c401e810f00d6038c537897502c604146bd89d109fe073c00589c3197e188c05288d319762bc43148c6314ca1abc6fe80271bba38ec134826504c2096c53184a50736030406a80d1021a299c08481110d06077c397896303ce078c37d86ed11d623a44278a5902ca05a442884270356044c039816d05da1f3444d40c197ba298c532878318ee3a745378bf308ea0a1442f876d146e077c10c81e703c6030409881a70f9a1b0c2b682f5186a2d0c1e74165812a0bd41fb416384ca096c26d848d0916086430d8a3714c612944428a6681c7099412d8517153e25d410c8a3714ce1fcc2548a6280d702dc087803d14de01c4132825b04a6071c256896512c6193428b8a6b06be299c3f9816514de299c3f985390a46272c28b81c704ca096c0b080f904e205bc001806b01a2298c57787c9146e03ec0ea85cf0b6a30d2035ca6f00ea145c5328a670fe6272c07c838903f2071c138816f02c214e42918a6b04ca098412d8253012e01ac5378a6b095a01d4132825b04a60044245807b02ba058c071822680d7186c0b48a6315de00a43e480fb01fe07544aa85cf05aa16d400382bb08a602641e8878f00d602f21c4ca6b0d3222bc06881110ce22fd430d41658712272c28b84ad00ea099412d801501a2298c25486fb146e23a40ea899d02ba123c0b2849287130e240ea877d00f50e2603a84ad02ba057c248816301c6272c53182270df60044474899d091d0d7e01e82690e2509c62ec8a66844f05a406f80950222307203dc1c706aa01ec533878b13ae2d9412b8a58844b1a1c47f40b7821e00f4537807104ca096c06e80db0d06298c112851714d611841138271038e01d43268097094a158c51b80b684e3089c01e8a6f044a096c038810f01b603743418a6304ca31c405b84a50ca2299a113c40704b6089428b8265004e01c401e8a6f021e036406d80dd0d06) (ReplayFast.packedGroup 6 0x2f9400485b911be00241d08027027e0fdc130825317ca14f46338525144e099412d802b00ce028c00c80e101bd0176132825b00ce009c00483a1025e0fbc030805d0056037c0708019014504be1cf85510d72299a02ec0090742009c132825b072e2b5c1fc8a6703f21fcc59081c7063500f6531890910421b3413e812f02dd0046008850f14c90046008803d004e0994004825b05ca0e842738ba1073226ea008c03d04c209a42538b5b002204fc00b80151809004600b801114de121c164403d804e0b9400483a114ca143c01e8a650a1e009c172800907420994130825304b6017401581690082010c58b805b17ca15f45ad852509660fdc6338087005e0bd201eca6f0afa2c5c01e8489178100f61d08169005700ac01e405d84b609941888027001209841298a650b0e013c0ac800f0026143c17284e7065a037c0708b21003201741cf839b0d72299a02ec01307422a041fc80a305c601740a58af4865b0e84218842d11be0ddc37c8b18862329942e3861a8343068420d4287850e164427d8b1a86170ea434842ed891227ca162c63711fa293a14ac62b1b223672139c57d1655089602b850b06d907460e8822511a60a045ee427185020a5212cc7cd0c82286419b4245903a25cc62f421199b620fc1088680847321844ec422f98fe290a113c6bb040a33c2112c20519e210e20fdc39b0dfd077653783a3148106fe4278a8a83171fd43b5413f97ca14fc56a40a594d6008c01280a48277009400f878c826f178c533413594c6129433f4133840e1d3c139411394d21fcc2e6410b920a3172071ccd319d100d601a835c816729bc2be839b0ab502be62e88eb10f2296203dc8b9163e220a01ec02906d900ee06581ab171500260048a6a80671fb43e140098012298a016c39b15a900260048a67005a299401e821d0066118401d8a2b05a61b4409b807a807700ec05782ff061d00ee533802d00661b040138461072e00243a78a65007a0874132826104b600ec17f82e9061e2fec19680610a4a225c059403b80660e5c0168a6714561d3c4fd8a05096e16e401384610012299401e821d04ca096c129842312c219f455381c70fc60efc4638bfa806700ec016800914ce1d3c5158a65007a0994130825b04a60f1c56482cd059e1b040198a2b05a604dc0b2403380663114174814b0c361fcc05988e511d629643dc864f070d02ce5328137073e22040e687a318b210cc33e816d0d9e224a01dc009005a299c3a78a2b14ca0994130825304ae1bb45998c3f02a20b3c019cc451472275a004ca6b005a299c3a780090dda28ac07187f30a8e07e42ef8033187e095c5ee8a6310722fcc0848b3302a239bc63b825900160a044e18cbf0c463314669877511a611d414282a902ea299401e821d004e3774134826504c2094c08580dd045e0bfc23085f70fc60c3c059803a821729dc6c88d9d0c56202c31f84791c7637f41e388831b9635ec5de83e9188a275c17482ab08a21cec4df86871c963a6c1c7839b0932050a01dc52500d219f463481bf00760912071ca67001230fc01686ed0e9e2ccc0a8825702ea28ac532803d043a098412980d114d63114174830700ae11ac4df8476816f05b408584f68067096c1328a6b14ce002412b8a650a162e84376802d0e9e28ac134826104a62ccc61f87f30bbe0544531874f0c62138c26b8c4513ae06dc08f82371546011404c85b317d21c92004ca670012298c0168a2b14ca00f410e826504c2094c535846101c600241d68a65005a29ac2308a6314ce28ac01e821d04ca098412d8253084610c444b830f022604dc44080330e9e0e0462280b6822729ac230874f14ca27ec16984b7164a2fec1aa8aa30dad038e17f830f07021b040e5858b09a212dc5b48542816f0ba42a140338dc622ea004ca63005a299c532803d04ca09841298033140e27f425b88970e9e28ac00484b713ce2394475813508a60f2c04c884f01c5002605b85b915aa04dc4408b69039a00243d18a590f9223a447b8c3510a602a44d240e396ee05aa019c02d14ce28ac3a789fb063216f4535803308a6213c474403382e200b41cf8a67112e1a44427802d11d222041cf803d026e299c44b8a6504ca00cc5328269092a18c2019c033039a07b44d240c9873615b41e740a983ce00fc25c40a588c22fea04fc84f176d01ee44081cc805b00b453140378cfa197a019ca67014a2d9412b895d12ae1e2c52c402d806601ec0168a6f01aa034424a8440805b01ec0198a6f007a009c535802d006e0b440998311031620d40fd809f14de29ac019803705a20c44532826911fa18c42468a4b111623aa04fc825088212345258882806f00b401989d1138601ec04f8a6f007a0874013826904ca096c393848d0916292c01b88fd11d6135c07a89971122223c0978b31094a233201bca6514d6142c18084af0aee31dc12c8cbf17e62d8465d8af11bfa2f746c888390016188c7258e9d14de11e46ee8e3b1b960fa4389810f14ce33145f282850fe60aa431c83dd0c860e4c33088831af6217c6ce8db316f637946fa8a511252395426b8a9b14221e5c4048d83006e32c408485eb0fa61c3c12b8bff0e9a044a01bca670fe61cdc37b8036805b29940198a6b00f629bc01e826504c2096c129813b015225cc0028a6514d6142c18084af14ce15b401680c9027e))))) (q (q (q (ReplayFast.packedGroup 6 0x244c1ca418994662ce20bdc96f0311059620c84171581057e2b98291087e164a0aeca6913ea1eda0acc3090b4613aa0a1c001049504fe24085a501ed04ce02b83608263282453440f7840a03da097c3410b7104763df849682372e34535410f8d9e2d52086c7c918fa00a207bc39b028502de6c880b681c3316c10c40df9b2229ac2bb8638816f29dc05b40d58132233205bcd9d101502c672a880681530c6434940a394d61184116409b94d205fc3d44097835623c2039c17f04e901ae53584670585019e5f786ba80bb12fc572830c80b7240c225403d910218ba008c4b70ada072a000ca65000209a4318800104d21c9c1308011181621ac3d54011800200f4134872714ca00241d0826504c2094c0088b65136e214446e884d109e1fdc1ab84af08fa019a008ca6704b6094c1328a650056000413487270022298c0048a2b026600b4622805d0006320c0f38ba100b62a9c28b884d038e2d5c208895a80cf1adc25580430736314202ec2f500860f3c16c837b07c601046218323060e0c940a58aea80b729946418ba10a2e26a2021c2f509c205b201eca67187e298c3e6803d184e032c06787a2807b09a4393800180022992015c355183d0066386894e800300ac737826900b600042bb8d7b18c621c40e7800b0f06299c00c8e9d002238ec0138ddd14c62f7441c8281156e32fc31183e91b2231dc4698cbb15e218a431c803d000235ec02d8c6310e2073c0058bdd05022adc65f86230012004453382690056298c01388d319762bc43148c77122a247400c8a6f10721e0c12d80431d3a392c71d8ddd04ca0984129806b196211d41748285198a217c2f5805d0ada0bfc21184431896310c549809507921bc4525405d9bfa04c40d385f117e6336c66e855d00ce1e9442989a9134e23743a289e2807b372c1ee864300e60a1442f8d9d007a36cc5bd8de51bea0a5c32d8a511bfa03645f9805d0ade0422039ccbb085d01ae50c819d01ed00ae0008009074209a400c8a6f09160c04246850b004e11f4129805b0152292c533825b04c209940088c630c361d446fe8bdd05022adc01580f705d205b453188fd122a247427a80430e2615b40388be5189626fc30e81ff0ca201140d48aa700d625cc5f18134805736442bb8d7b10e2073c0058cbf0c4632ec57886290c72142c180847d1d3a11e47258e3b1bba372c1f4810f07ba0a14321885f072636743308db316f637946fa8a511252395454d8a110f2e2ef43c18c77198a0d345ff400180b6318c43881cf00161e0c53380191d3a29bc00884791c9638ec00483a1004e3774132826104a6096c000850b0916123430d8a4b14c62f745f987511bfa20e44818281156e364465f8cbb0c462bc40398cb108ea0a1415484e309ae2a241cd8c7711da04242078a77052a3674405863f0c860e4c33080970a46331404d8a4b14c622e442389b50012245448e89030056189c434888d02f60b1c4e487148137372c5bd8de51bea29444948e55153628443cb85c30b5a130c5c287290f26026404d409784c209a41b140738032299c3f9826104d21cdc537839b012d000653389b50146298c4818001048a1f3412c86fd0239000653380a300e609a412d801914de010c221807314c60bfc130825300121ffc46f8c550e8a04a40e681eb0c3a000425b8c211495028e2bb80111b2239bc02d8c6310e2073c005878314ce006474e8a6f004e3774132826104b609a46e583e9073627443ff8ab711a6041462a8c77174232fc65d80670f661ed43d7862315e22fcc6628475050a0aa431c83dd0c86298c5ee8839120609f404b8cb10212130c2d68a771b0a170c5818be70219025e4da8245075630ec25b8bc517ca12fa039c41310da21a411a40678a2e035406884c100cd01762f88cc50699016e02d885106022d9202dc0090742299c02d8705003229bc132826104a6096c02e850b048612bc23e8a630da215b405b839b18b101764db870514ea208c4268a6706a2298a02dc9b70e0a299c02d870514ce0064537800907420994130825304b6142c12184e3095e298c1cd8ac90da215b404d809301161df422b405b94ea208c42689f50fe629f453140438a2a233a00cc01914cd00f66ee8dcb1af6360c5818b7b1bca2ef405840198032145c004803d002228ac129826504d2096c0998027112e00b400c851700120e8429e852d14ca142c08d8043038e2a9c59081e703c60fe416c81fa808729941d0896312d208744bb813b162e0fe4030867d1642275c03a8355012e0f3201ec6b91102237443f802f0a162992017c1cd13450066132825b174200645338897004e00241d080410086016c129826504d2096c099802f04c20bd45158a63008231ec169887f02c900be1fa8525079d00a63e487d714f50066008826504b6006404a802f02d200a401e802f0012006404a81690052247448a8a63043a004412d8a671456236c4b1896517c6267c4f6403d891e12440af821903aa0572017c03d00ea009c00c82d904ca002412d83a114ca2a9c0178a670396225c29e852d03c607ea01ec07300ea006416c826504c2094c12d84b7140e08fa015c821127e2d3c0048a63007a245448e8be280330064129826504d2096c533813300ba14f45f2826118ce14945d08b2105ea01f403c82368033094c132826904b6299c099805d0a7a) (q (ReplayFast.packedGroup 6 0x2324440887f0f4500ae5338a6b0056095412e8a6f091612345728001016206a4006842284bb0974015863114d50976533802b04aa16945378759050d096650c8b4f0d7e1b1a12aca6316b2299a015ca6708d200aa11ac5a708ed07ce48a88f511d1032e1d0846101e902c65318b59000211dc12c402b98c621c45ee81d10592038c531823502fe29ac00080cb14ce1fcc005856f198a189439b878308c629bc0f98c1318ee372c1388349199e225415483ab18c621c45ee81d10592038c0058a670ade3314312878314c631dc1388349199e225415481f307d21fcc39b8c130e1a372c61f8e3b046a05fc535846314de39bc6ee85a704ba09546fe802b08c629bc1cd8a630196299c3f9873714d6211c4da87fd0ffe240c3e0827d110607d412289cb174224540b78bc5189205e45f281f905ea2efa015cd7b0aee00ac18683dd0c860e4c1e58263069a015c2358273016229446fa8de517ee364459f43cb9af6118c1f48dcb1c763a747378ddd066e37946fa8a5112521fa45088bbd0f2d0eae1d58d7b061a0f741e58263069a0a7c3b243cb800211dc6fe8dcb1d3a29bc737833708a215f438943ab94c60eac42389b50ffa240c3e0827d15fe07d44e586bf0e4224ec1e5847284b31fcc368842104b111de23082ff160d07ce5338a630da21c343f984210f9a1cdc31b86c3035623f44f181cd0d4623c43cd87330d1607ca11aca67046a298a23ac157048d11ce40c81cc828f12240a340a181a60282025c04b0819029616c80a488e3214c4e489a8822f045c59344638e86299c53187f315f610843868c2688af2d8c5dd425b922a096a22ac17f030a1312143ca6f14560a1a228ce3b1bba0fa45eb42b39b960fa4159427d920209f2225c39b05ea23fa0bdc9c9135a05ea220ca6b0742306c400443f93c6218a21cc50909020562212c425199d05660c18158886f2b0420642e780a20b9a051c0a314d510c618c88e6842b0e2c10a40b7816e3742217c8c3115110963c18348884705a42f081f701160f9406440b19c9638ec23c8c271252198474e80b088431cfc3858c1286771c2c19d432d8c920cb220dcc5f096e1e02207c903108e0982112c8470449101e503877087ff301c1e843379b060cda1fbc34917a909ce20681e704e50cde1888336817f06140bf80be87eb29ac172846b18ad03be3f98a6681cf03ac07780f301cd038625884b501c10fc617f8a6a87c30e8c21e8bf887a315dc5fb438d99620e321e6c70b13490f2e3e68646878b21441d0842511c90b8e6c182e287830fc456e83f682d705ac0e68ade874b272c51785ba814302841d243bf9b0a144a1dcc91b0fe62b1a1dac50f07150ec64e58ab48107034410180828733060c27a86bc82b313d40ac4337866e36446cc4395920623a21c8ca6b06fa116c1bb431588fa05b2035ca6b002e005418a806a84df29a41898b9104dd07460e88b7918ee09c2070c0e114c90e3e40e8b48825f28ac097438d97aa0d04169438b94ca015c14f81d487132fcc41c82b086eb1e0c1a34361940a21ac464435f8afa0b941da435d923622ba1abca6f0afa0f821a8c00104ed0d3e1388346868333141a340b981720d22033c62100cd07b61cd81ec834b13142658b09040e0a4c2ac41a38346069219bcdb516f50cb66da8be6863736d431f429594ee0a52188ca771b3d0c3642f829485c7217c6cf428599ce0a12169cce70841073e0e78cbc8593073c65f400b839e002a162c8130a910b0e40985ea8503204c65d41d18502144206bc28109fd031e07680d7179500ae0158a648187030c063419388de07420a2c19302890a2e4358a0a826704cc532407380e629a2143cc6714dd09f650a87ce84eb1d4c56f4269964629ba08aca370a3a045434b41a790e6069a08ec11d14c5017602e8a6e84cb113c143413b85b204ea130c91b131623c212dc8f50695019e31180670435068e0d184fe81c7299c662856f01c5096638682c484a7073c0058cbf0c45092e1cc86ac847f29a411ac7f31791089e2ba8762844b240c62e41f7802607da10ac07f02d9084610a851714ca075c55c8a9e83d7089453541df9362160a0e8c2a50af6166c145414d89b20ee20a4c39707c5001e3ed800681f303e41db41458292054c246814481cf281c1ba816f16222922019c7370f8a00ca065ca670e6e1fcc1e240b98f06299205bcb7d1b2217fa024c4710a1a0a2a01dca6314ce012405b8bdd050213fc0e7800b1bfa15342a982070172039444083b300762b646e58cb1040a32f453489c30c462fbc1138609088e277415481d10fae19cc4758a651236247448a8c6b1bba39bc0ef83e9108e392c6bd897b1c76114205cc205017102de05b8205017329a44f181ea816f02dc3278a66816f012444080e701962f7414084ff039e002c4e18cbf0c4637f42a685550a82154c297820710a213242d8838b1b9632c404c820519722fbc5348cf114ce331435d87f3055218242e680b916ce364406f81d1052605341ee80b70742246c5bd8ddd1bca0fa461886591bea294415b8a6518d6061473788471af615dc35683cf104e100c343803913ae08440a780910cd1028e28780a2845b298c08e80fb0d3507ae5348207098a1fcc533404991c2238c2a98851009215342aa892b049506a60b48039123d04c653487050261069e3aa8b8a833b) (ReplayFast.packedGroup 6 0x123c244416794d2169c0bf820504fe09b437a415b82b6059c27340f381da03cc16b4191889e0a4426f4187875e080c51d401794ca064425f400f802e061c007422f81ae08bc53244ab9cd212aa1ffce6707fd0fee73383fa891f399c25544759c823942237ce3f0cdd0c466c2831088af39bc2c244079cde101a210ce6f0841108e737861486370c6c21143dd87ba108a200cc150c850ff618d864287c33054322437586361912140c28115e10d261a48af0869f19246e9421f843e29aa0f7c1ef14c902e605c834e82d727d40b540858b3a02121afc5a508dd0ac6519851a85571434534422986ea29920fec5a707c1051e2478a64825f004c09740b9834602e2090c17f0ada0f8c62c867b05d2010c33e82ab007e115c1148c388187068c63b82b1017229943c18bd4810b0a8c061406f94ca143c02b83a7010a0d7c1cd846b05ca0c1c0c084d308e9012e0258a64809b29ac01883a7010a0d7c493846b05ca27340b4840307fa10040a382bb02da07f4026803f00de0dbc09085028b5f27f450e89fa810709fc0418b89137d117e13f8b69010e022c4e6445d87ea29921d4c051014205a217dca6b06020a7c477827904ed0126535820f04ca299402480d085b70e9c22e4215920a26cc2df41658b4e2964430881081a329ac1d38a650096117414f817f0a1e015c1d480d100fe031410a82f305760b3c16d816503ca0bec62b845f04cd08de11e8c4b029e08da2cdcb9b0abd05ce0b9865310f21d340b483b518c115c62b88a6288df1204237459390d62814488458794de27f450e85b68ae7052402144e785d623dc47842dd94c620e45ee82dc882f0b3c20b44b9996229945ee80d718ee08bc65c8389069d055e532850f02ae12e427345718be61c1a0d1c1a314c911be18087e48587318c1618a6516960e645c2413789521b4c09b40b59b220a92023c0b5136a211c48185630e1610c2006c17f0556079c0a5869d02d2011c006445d94ca05fc25f861b035110de534827f02fe0a7c0288313087a076410042dd9b2225fa08bc2dd14ca012c0bf829f05d2010c59381170ae215cc22e846f086d08ae0bf827f008615c42b9822b18210ace5328c770565053671d84790299160e1f482b48a6329943c18c7718c633cc29845818c9616022bfcddd07d21d9a161cbdd14c62fcc41c82c2871b31dc1ba8a64869f1e0c1c642b38f060d3a0e2cddd056506fe53781bf04ea0712126c90d04990dce53485a906e502a60548a6e84930a04667403d922a247461d80e714c6240c50382450d921294124803d023a1f643f085f5076e2b142bf8c5e8697211c1a58b970f950bc65378a0705e109261248a628b0318ec35087308a371cdc3c886eb0a3515fe40c875c849318ec12445798542233a135c26b14d1012e0bf804a84d7186c14f826a8aeb37741f487948ad70bd43c34569839a1b422b2c0e910d221222b1c70d109626922afc60b118115761f48b5e8ab70f340d5407580ea08420edca6503ce013c0ed455992361c7a2aac8b7116623aa2a6ca4b067109d636c82748a93242c0b442e785da0b9a111c4a512fa088a1bac38906e9151e5d18a68844725e425242178446085c18942758e0209d2141c01b003a024213cc2790505074e53581d302d9150e191830a8a8329a441b867b0e9e1fcc29fc68513ad14660bf82ff00aa03743d0411994d229bc5158119185e146229cca63169a29ea297c13b008514965b58aba8a3f0a2440745198e9e1eda289c91b108e144c43a8b1c8a27246c4238b1d10f2200a288c91b11050cee386833a84bf097c1f482ac8a1b1f4c38285e48a132fb453445018736010a27fc427008513ee481844d108e016c40144f7839e002a0dec2930fa606f2279c60b05690a0e141880e89c329b43d343e181b20f821c4cbdd0712298a26cc3410509134623c8e628987399c26143db9c820f6a265c46908f10926350824886e729a413f8372899326dc58944c59cce38fc72884c388d22e4a025c1e7053e012a14dc29b03a913065e8870914de281c5e88701176d12fe14f85c8888b29bc43b84448977106c0f0447f96a639bc23f44b98a3a22ba258c91b158d0b5e48d886105ad055628a815487631fe448e83b083df07bc44982f482ab0a840aa443590d210d2255ce6f0c25128e52c851f0bdd12867338518893f065c0cc89a4892f1fc43fc8a7a892738ec3bf44918a0228d220cca590eb5105e3b78417083229e2247c50f02ad08be3c1822e89130f2c0f04487930e29620d1c783034511fe2038e67051a184c1e544639c7e118a156cdf3055911ce3088e6487b70f6c72b44699252198a231c9291cad11466f38df68847379432b400b8016188a210ce9b0cd9106e74d8616880f3a7433643ff9d3a18621e5ce9d0c2d0ed604c85ae83db26dc0f643058bfa180210ac0d1042906960d28a6884ab131c12a400f801e27da006c00d060904be006892c817b04bc5374063944e018c05e43ab8e7a101a062c3b514c9030e06280c2814b0294535434d90da2af20a2c20902890b1614082c482bf13cc0af403d8e9200f2125c2fd04950a961ff8a6a8503074414042879292131a0d1c1a3148509f64d689c9135109ce1ee8644809315e4152804884c71edc12ec91b0e162684386898b11c9095620d893c816310f4623402b94ce298c3e6802b140e))) (q (q (ReplayFast.packedGroup 6 0xb246318281001633cc35d82a907d2299463b8783054e0a54535857703ea29ac2bb8cf314c620e45f98bdd01ae068c1648c6305021aec00582a914d2299c05d8c7714ca1e0c1538295088a0e6c1f483ab1c76246c21e85a705fe14c409083111c96364432e832d07c2092428b84af02aa372c301855d052e11fc15a860b1736211c61d89b5163a07cc110424994d6298c5348a670176299422285a7075604845fe851d0a1107d66fe8511159a35ec6e5833704e60e4c6c887850c06157452884570abe2e6c6628ada83e722ac2c041559236298c4e782390f4e03de4cd8a468177299c1788a6901ee169c6fe83e91bba2f7406b8bf314c620e40d182c90016299c1d8856f19e638ec23c815503e605f45358d9114ca31dc6e58577071202ec53187dd042a211c3cc81f50e4102ee6bd835b0c721b2c1c9822b0d762cfc5fb857f14a2115c50d8de10c061e145978cc5017507ce0aa8e3b14d203dc2d38dfd07d237745ee80d717e6298c41c81a30592002c533856f19e6318c14086bb055229ac6c880df0492318c531883917e633cc5ee8a6518ee1e0c15380f714d2169c532878318ee37f471d8ddd19e6299c0aa8a6b0aee298c41c8bf317ba035c0d182c918c60a0400586bb0552037c1f48d91076207cc6bd8b3f08020e4c23c84930f0a15fc5288469080e07841e5848f08c6286c6f0834f1736331456d42499b961b2c1c98255165e331412442558aee298c41c8bf317ba035c0d182c918c60a0435d84791c76169c6fe839b07d23774152857f14a211a423a84071c960784172857d0796123c2318a1b1bc2180c3c28d7b070a220c53283f904da0ba417a422b81ae068c16487830691058e09d816c82ab29a407b85a71bfa0fa46ee8bdd01ae2fcc531883903460b240058a6719e60a2c0b18dcb02aa299463b8c6302fe1e0c14082a70d7602d4154857f052a294436582b714d615dc6c8803d1af61e143018de114360f6c0e28cc515b62e6a0beca630fba085437089b7076223f450c86370a36205c372883082ab2ac443f80e681ef0e6c5ee80d717e6298c41c81a3059203dc071800b19e61aec1548e3b14d615dc1f48ddd14ce0ec42b78a6904ca05543ee89b70dc2085421d8a6518ee2d046e5838902fa03dc534857d0e2505f67258d9101be1b2c38982051786151c6628be50af6203c05d8b2f180e0f442bf829708ea29442ba8dfd0c060bfc2308785061e35ec10e8245120617f43288134800f1b8453187dd01d603b42fc86a3026a0b5447b8453013209544b78971076e125c3b58459000d05565ee80d717e6298c41c81a3059203dc071800b19e61aec1548a6b0aee0fa46ee8a6918c6364406f81551c9629940bf878318ee0a9c6038401041a26d41228c3b0e262f645f2851d178a1d843af817c841b364471d8d7b0f0a0cb42bf829708ea15d4268834e82ab03dc534857d0e2504862be83a708ee2cdc106842c81ef299c5318163156221fc0738a670516372c1f48ddd19e629943c18bdd17e6298c41c81a301ae0b2463b838906921aec00582a901be1b2c71d8a6b0aee3644534817f007a35ec59f8bf70afe0a5c631830514d2299c532817f140e0a2c535839b0afa143c0aa82e901ee048424c84ad089204ec0ed822a860b0a9c725857081cf0bdc20c403d940e298c4da824501ce211c481803d02fa0e54252811d0526029442a83048ae3364471d83e91bba35ec3c286031bc215d45a98421055a1814268c5311735133e02184990275115e234846308ad132e2ba847489831a8c30388848977298c39e8a07099e260221dca6311fa10ec26344ab94a211d217ccb9b095509a61c9857082fb298c4818c3b02f9027e53789b7140e313c04f8a6f136e313c3a3874913d628b44a18268813f13042de809f129a1c0417c44759c7611e42348b5308af101c24783cb03c110961f48a1b038a11d42688424884338ec23c845687b70f6c71d847909961082057c43d08a602ba211ce3b08f211a423184ba8843123c23784228837286c15b8bb10cce10840f0841b08f2123a05bc3bf016d15162ea8a6283e7298c50c88fd0c82211c4dc854503e6296a2b8c76714a211fa2adce3b08f2155e5a984690975146e53188fd0ae228fa25dc421091e12ea23fce3b08f211fa26fca6310a20bfc4a8442d8b4e10b406e80db0d06155a255ca510abe2d4c22bc77f1cc6109633384ab0a35080e196860309be1574101437587d20dd210aca150429103e6fe8a51075e286c6f08603069e372c2448b9a878f26d4207426d8a1e09b205dc1a3084900d628782e514c612bc01a80bb07420dec1e380428847108c731845703c102ee28782e514c612bc05d840905ea0f1c02a8c288a37115c21181e08a1b069c5d44503998a087a273c8fd121e2a72007c00f02d1137e1f4827288ff198423f44d385d2024225fc861123623f44fc858912ce1b54252449385c60cb46c8878482c31fcc0b0441398ee298c41c8bf317ba12e432e878509de35ec6318413108e21b4434880284070e4c5288202881f158c42383cd081d12264da8413108e158c2ad444191fa29a410388270f6e176c0b88b98827329cc06581391342213c5b342d794ca31dc16b43af9762199c20381e10796124c255415d94d216243d380cd01d21c2c0ae42d78f0613ba136c04f0881080e5a9846907fe) (ReplayFast.packedGroup 6 0x2f7406b800b1962073c5f98a631072068c5f784f718c6364408d81b51b9607cc67886bb0436042409282d701be0a9430186cb0afe37842ba82b703ea06d46e58a6b1b22298c5ee8c6300162fcc41c81f319e2042406b8cb1039e068c5f786bb054a15fc6ee83e909ee086c06f86cb0aee04943018575056e3784532878318ee0b5c052818b1c76181402541f59bfa103c50d804717622e6c21241f3836a372c08d8a6b1b222f74531883917e6002c6588c63058a0fa46ee80d7039e068c5f784f7031237f408484e9050a0aa406f82a50d9615fc52882b708ea06246fe8dcb14c60fa42bb8ddd008e35ec3c286031bc2286c5d88420836b29ac2bb8d9117ba035c0058cb1039e2fcc531883903462fbc27b811b14ce225c0da84891af618a431c8dfd18c60b1408484e90f0a0a14603809e83db294415b840e836b046c5358d9114c62f74631800b07d215dc6ee80d71962073c5f9883903462fbc27b818919e21aec10d8109024a037c60383fd065a15fc5328c7705ae1e0c052818b069e15d415b847483173644531883917e6002c6588bdd17361ffc2578b850a050626000823482372f7406b800b1962073c5f98a631072068c5f78cf30d7629ac6c88c630212046c6e582a50afe13dc10d80df07d237742bb8c07080206245ee80d7001632c40e78bf314c620e40d18bef19e61aec5358d910212046c6e582a50afe15b41cd84f70436037c1f48ddd0aee301c200843d0ae638ec14b8a650ae21ffc25741899bfa294415b82d70cba180c6f08a1b1762108208dca6b1b22298c5ee8c6300162fcc41c8cf30212035c65881cf03462fbc35d8c0709ee086c06f85770316298c47e8a6904ca002c102856d14ce21ac50287d114fe23c44a882350b4e299405285090542312c08d81888317062c6fe809f14c620e45f9800b17ba0b5c32e418b97ba035c0058cb1039e2fcc531883903462fbc67986bb09ee086c06f83e91bba15dc6c88c630212301c20081171c763314196857f052e11d42ba834f14ca31dc1068783014a087c3ff84af1709062659b869d0296062433e412594c62f74631800b17e620e40848124831308145744165852e11d2092c2d70cb9045e0058bf317ba298c41c81090a62197207bcddd07d229ac2bb840081d338ec22b40e79c76115a071ca51007903863018a511bc2106a068cc77071102fe5ee8c77045d012e5a982ad084100ce6f08a1b0845002e531800b0096299c39b8c3f01c200cc38688be8093147414f84148067298c0258a67139e002c61f8a5901c2317447b8a6b14ca031402b8737017e09f451987cd042a11142f285e9134600cc3e18c6d04ca272c37d8a7b0316071c507818f10ba2594024820f0b3a0342070ca6b0016012c53380c514c611140fe80ef17b5031653189cf187e29644fc82b10ad2129443a881481770e0401f812480ff298c2f68ba480f738ec13982688097002c0158a64807b0adc1d7400b94ca00f453380bb14d2111453189cf0a66002c07480cf1236274a005cbdd01ae31dc11782c9001633cc01e8a63017629a453284450a660a7c284820500f635ec1ad8dfd0b3a38ec3c1826514ce0eac23c89cf0ade039c631827106921aec186804b00fe29ac6c880d118ba15dc59f8e4b11fa372c1018785165e33141b2404b807a298c05d8a6914ca1114299807b1af62f7406b8c77045e0b240058cf306b61e0c53389cf01ce318c13883490d760c3471d83ab08f228cc2b78a6b0aee012c72580e1019a2dc46c88b3f018a1e145978cc506c903166fe8203018a372a070c0bb007a11145348a65053e1424531853314ce273c0bf8a5902ca31740f689a8818b23f42aa407f81ee2962025ca6500ae29a4018817f04ca0a7c10783a7002e0b6c062804b01c204b4206826b0c360b0403f816d093a07940f4859d082d01166c883f5054a392c022409f9c760fa46ee840107260cb4022408588d615ac37f404d96a6286c210403d94d615dc531803d0fba299c1d883e91bba02ec6798a6917ba035c71d809f136e1b840be8215073607f45328c77000e372c6fe822f09760b240058d9107ea392c0268bdd01ae31dc11782c901c61aea026c21b01be1b2c1c9847514a215fc5fb8b3f1af6240c3cc85fd048a04d4390872d0b8901162bf84aa807b299c1788e3b17ba035c63181d10592002c1f48ddd017615bc6798a69007a01146e58a6b1b2207f46fe804d1c9629943c18c7704e20d2435d82a901be1b2c1c9847514a215fc1528b2f198a0d92026c57d14d609941cd820f010a0132022ca6705e20ec453180bb14d2190447e8a19008a286431b8a6311fa190417883b114b229ac52386db03fa265449b8a17098e222c52d891514c1011653581fd01ea239c48a868f14ca222c361811d05261f840228a5b036900f653382f11c762f7406b8c6303a20b2400583e91bba02ec2b78cf314d20a2c6e58a6518ee05fc3c1827106921aec15481171c9629ac2bb81fd1bfa364401e80df1af61b2c59f839317ee15fc5288b530842286c6f086030f0a0624597411794ce02ec1458a6905e20e6c2be811683131e0c6628364824333141b240bb94ce04840be8a630176273c17b8a591236111407380af073621d441788c503120b442028a8482ab318c6798cc515b5048605d8a67075611e471d8a6310722fcc5ee80d70346)) (q (ReplayFast.packedGroup 6 0xcc4fc84dd0d52299451b80bb0a1e074c0118500806700cc01a8a6b14d229940068e4b0a1e15b41cd80b3095e133a019c033006a15b40078a6b001a392c39c8a650a1e0e6c11d4033806a10f4535856d001a392c2308961006500d60078a63001a392c5338acd01e612fc01a816714c900d650284e680670244532400f801a392c5ee80d7001632c40e78bf314c620e40d18bef14ce13dc6ee800f136e00d45378a2b0d8209d467986bb04362b4c4f58a650972372c5358d9101be16dc2dc850f180e0a941f48577096e1d5425784010afe28b420c82f512be033c2b086c505a235ec29a8e3b0f0a37f41c98032806b003c0068e4b14ce298c5328a6b0a1e04c4257803500be00347258a6b14ca143c007857d00960e6c4db8e4b14c604ac1d08a7300da21b436c82871459017e2b680b30736133a025c57d075a1184095403594ca00347258a6b0a1e003c2be84af05ca26dc533827513d600d400789b714ce09d44f5800d1c9615f453582e514ca298c08d8a73075a018404840358ada0e6c17a8077186a1f2c475400f9bba00347258bdd01ae002c65881cf17e6298c41c81a317de299c27b8c63058a00d45378ad31b9604641f48a6b0aee299463b810909d21e0c1428e3b05520a54365800f1bfa02d41c9857f14a2108c50d8de10c0636443c2865d1af613bc0238cf2801f143c172843d072e14640a48461048e01840498403030e129c25983d3001d00ce3018a51006500d6531800b001a392c533857d009629ac1728a650a1e12bc02f8a65001a392c01a8a6b0a1e12bc005827f040a15f42b680b308961264513816280bf29a43f9856d07360e9c22582f503f21f2c457840903a60dec049805f0086110435a403594c6012c0068e4b0afa299c5158a6b00ca15b41cd83a714ca0bb42878035095e14ba032c50d140a21ac3a989fa80970034725857d075a29ac172846117d62fec532400d8096003403280a714ce29bc4db891b170221dc532875514fe041c5168a8d11e212dc28b83970475029e0328ad314cd01960068a6714c60584006804b17ba035c0058cb1039e2fcc531883903462fbc23c84f719e61aec10d80e11bfa2b3448d8dcb09720a5403288831af629ac6c882e30f0a15dc71d820280cb002c5318acd0ada299448d8a67076229a410289b70caa09d443b8b7315ce1ce45468a6b015e06744e9890514fe243c1d985af076a0e1c28e87f1092e1bec0ef827f0a121ad438b8af50a96019449d82d1014d03865348205001a012c07081170ada077421e856d14ca25841f683eb17f5045e19f8a6311fa205c53380f314ca29a42d3816f0962147428440e194c6299c13a8a6b09c201da006c04b14ce003453780db01c200345378a67009619545318a6904fe0ec448d8b8110ee081c53f81070b0e00fc47840e1975e2e0206dca6f14ce195453187f312421ae40e5874f122e21f443d89fd067604343d1403f94ca23dc0bf83130a3a1a643528471032900360258bdd14c620e45f9800b1962318c16280d7039e068c5f78a6708f213dc0068dfd159a372c06d82251af618a401f8a6b1b2215dc31c810909d21e141428b3f1c76080a06dc04b14c600345668dcb00162fcc5ee883918c633cc08480d71962073c0d18bef0d7614446bd833705c613dc10d82951bfa11e45358d910aee1e1471d83750c060e4c2ae82d705f100fe3f9891b0caa2a3439c884d06860e1c19787a2801b298c025800d14ca00fc53387f314d60e8c21e856d08c2036c2d38a6702ba298a06dc9610ae60aec048804f16d62ff201fc04b001a29ac06d8a6714c6057401f40db874610f40a1400d801a29ac025800b088615b453482050b4e077453285090542312c535846107da0c3a006ca6b0096036c535800d0095036e5338361007f298c53387f3074610f42b686550ae6246c4fc8a65115e1aa405d400d801615b41d18a69040a03842e582bb087a298c2b98235007e2dcc06d8353059a003453240e194ce298c50284e680972f7406b800b1962073c5f98a631072068c5f78a6709ee37740258a6f07d2045c3608cf30d76086c0708397087a299c0258a6f022e09d44db8a2b14ca2b4c4f581070b7212dc53f85731576145c25740e19bfa046c6e584fb097229ac6c880df0d9635ec15285770f0a15fc07041179b2229ac0c5804b14c620e45f9800b17ba04245ee80d7001632c40e78bf314c620e40d18bef09ee318c16284e9050a0aa42bb8dcb07d229bc6ee8a67052a0a94365857f1c760a5c2ad85750c061e1408b8d7b0d7226d42b18847079a0c620dac2b70ab5062e0258ad314cd01de1cd856d087a15cc1c0818a80972f7406b800b1962073c5f98a631072068c5f78a67009629ac0b08cf30d7612e427b821b052a0fa46ee85771b22301c2008131040a0e6c2b681b50016012c5358a650f06298c5338bdd01ae32c40e78bf31072068c5f7816119e61aec25c8d91180e13dc10d82950aee07cc53185d114ce04c41d889b7046a01dc5e887170e3210ea0f9cdfd0826046c04f41b59b96172c15282bb0afe062c6fe8a51056e11d4005856d14c6299c09882050736172c15d818b1bfa372c6c883e90aee377427d8d7b0f0a180c6f08a1b176210820c5ca6514c6299c098839b0ada10f411a857300ee013c292411b94ce298c13a850c80970fa453585771bba) (ReplayFast.packedGroup 6 0x33c435d81f114ce298c63b813118c609c401f883917e613bc1888a65003629ac2bb8d91024a0cb42bf83e900ce0a5407b8ddd150e11e471d8297198a087c1a785751bc2115c50d82ad1bfa18140068dca80c3298c533816105d22992025c003009629940058a6905d226dc14f820514d6015c030806b04fe2a52035c355010201e40cc867503ad0186044807d03ae2a9c0cc8674806728b452c80328097299c0018a65009600dc32a891b1b9633cc5ee80d7001632c40e78bf314c620e40d18bef0d7629a417484b918ee003c1888067052a144c5358d911af62e6c1e8865d016e182c1ba855d0b060adc00582e914d605e40bf827f02ae231c725809900c211d201bccf317ba035c0058cb1039e2fcc531883903462fbc35d8a6905d212e463b800f0622019c14a80f71b9605e413f88c701320fa46ee847914d636442bb83d10cba15fc30185751bc20adc030803701ce392c50d81671bf901864db8a6314ce09d41d989eb0832296440a8bd1094a1c6438d82d4809729a45328a6b14c6002c00182e90ba223f44db8a6707620814012802102f2053c33e817f04fe09944638a9501320f241e1807d1406151455386a50d4e03e440f82a1047a2a4c42387e7160a216c3918715128100de2ba82b708e900ce24f8517071500365318a6700060584174815d075a29ac23087f3003a05e4172857d0146003418787c707de28dc252838303f225cc06386951056257c46f88e10e8a201200dca63004a008453386c105d2053c33e8540801f2a1c6588b4b198a08a2006c3ad08c20b942be80a307de28dc30f400394ce298c0068003136e04c4532829f001e29bc515827513d629ac2db85b900ae29fc3aa8abb08d6127c3ad8517183a00cc10c821d038e15844998964802315b41cd84fe801f002c5318a67000604c4102856d001a299414f89b704fe05fc1328a6b00ae003c38289bd000219d413b82f30b3a06c40d7823703fd003e006800b000629945318a6702620a7c535805704fe05fc102856d136e003c05d84e502461ffc33a8b550e321c6c0d98b3d05a9003e0068a6314ce000c0988a65053e29ac02b85330ada0e6c235806109fd000e0068a67001e0044532806b14ca298c007800d003629ac02b804b044a00dc1c08b5508d613f40018a6714c60a0c18b8371043a145c33a81c30e82295c385870d13c618b44fa8486806f29ac006846b006d01ae537858b0d720e7c440887f039a3154535805708d601ac27f403794d629940068057084e00dc0078a6700221402025c037001a299453580570016299c007801100a2119c21e83a300e60aec1b887ff001a29ac2338a6500ae002c533800f002200dc028843d074601cc15d83710a2e012c5fd821d0dbe006c53180b102da000c5aa86bf09fa0b843a08a570e1a278c4fa862d130d01ce04985cb18c2209a01bca63001e299c005801b0b1210fc5cf8c5514d623f400682bf10c2299402b8a330022109c1fa80370bca01ac039843d00a20e6c17a816d01260f5c16688270cee0ea2039c63d057a06742aa86ed1232308a035c10f095d006e53287830016299c007801114c62f7406b8cb1039e318c0e88bef001a0e6c5358d9107ea15dc02b846b1c96109c01b8cf100ce1aec63b863904e200fc60380f700d6002c6588bdd18c60744006800f14ce0044532803719e21e0c63b8271007e29ac2bb8d9101ae073c033863917de1aec60383f51c96225c039800d14ca003c53580570016299c00880510886006c08287ff01822dac0c982df104e312a00dc00f14ce002c44b8cb117ba318c0e8800d0022299401b8cf10f0631dc138803f14d615dc6c880d7039e019c31c8bef0d76301c07b805708d6109c1fa8e4b1af61e14196857f00ee000c00d838116aa2fec5b584fd043a070c3a0884f109a238c4fa84cd16ad01de5358577001632c45ee8b85198a0acc5a58e3b17360a5c1a784ca80e737f42448d7b0f0a027a035cdcb00860a940018381095e15fc71d8b6b062e1ffc14b821d1af62d540e1878505c21d0430189e30aea104423a403794d6015c2358427073609fc14f817f040a09941ce800100621d942ce8237062e0b7c01b81a8801f00345338a6904fe003c532829f02fe01cc005800d00d62992039ca6f1702081c53f83131519003e5ee80d7001632c40e78c6303a22fbc67986bb00ce037c6c8800d14ce37741f48a650f060fd4725806b151e372c365807314ce002c0068a6500d629bc5158a6902fe2a3c14f8a6b013610dc1cb85a10b2e003c3ff81ee80e737f463b8271007e0a942bf8a51056e156a035ca6b08d6015c2138a69053e0e74018856d040a0994284839b0b3a312c18782df02d200de0418036807f0fdc01f406194ca298c533813111fa2b4c28485910b3a018438487010e321c6c4a7846514b101860058a6314ce04c413f89b71682081453289a70cea2dac179837d035a2b042b38aa28097014403582e7104e012a02fc057020602ea025c05105da01ac2a48090807f0d04169403594d21fb43e485cc8067299402b8ae1096a04b2007c17f053e014413f80d9087a01cc10382010a520b346308a85164a2a4c10b89c108550036533800f0caa28cc531800d14de036c534827f0762246c5c08877040e29fc2db858711e200fc546400d94c6299c007800d1c9629ac48d80350ada)))) (q (q (ReplayFast.packedGroup 6 0x18e43658a65006e05fc05c82a50afe294415b8033007a26dc13a89eb157613ec1e288e70a2e35ec61a87851c76013c0ed860306de3784585804c807b003432f8306806715b40f481e703ca19f461a83e311d2112425e8c30801b15b40458abf0d7a0c742a1400394ce298c001800d14de28ac01e8c53170221dc5348a7f0eaa1d4c2db85871402299417489b7157629ac4e489cb006619540ca891b02b6125c34c403d97ba035c0058cb1039e003453780bf17de299c5698dcb000607c45318ddd07d200f40258a65007a00345378a671456000c17489b704ea27ac53585b90eaa00ca025ca6919e204c435c80670d76318c63b8a6b1b221174440887f01be09c42bb8e4b039a1b2c01f8c55054a35ec2bf87850c0615d40da403d801600345338ad307d237745ee80d71962073c53780bf17de372c515800303e213dc068811907ee13641548a6500360ba467989b704ea27ac01f8c7714d6364406f85b9054a003c2bb86cb14fe1d542bf865d17a22aec30187090aea378415b855b0846392c156895f0c0a1b145cd403b854a1e141ee86031bc2114415a841a801b012c0358003001a29ac01e800b14ce298c0308a650262331402b8d9100de06142f282070d0a1fd401d8bdd01ae32c40e780bf17de33c435d81f118ee318c138803f150e0d1c5a583110aee19741968c5517360d3c2ae820b03020e9c72582cd00ce0a541ba80888077081c5318877007616bc13e815b021901be5338a630262081c010802514ca19f40a789d70526044a01eca6b0aee2f7406b800b1962073c05f8bef00c233c435d81f114ce298c63b813118c609c401f8a87198a0d1c5a583110412082c033829514ca03dc037839b1c9600f40c2818118aa0b345e68d91173638ec2a9865d069e0cb42ae857502c900f6005820914c6299c030813114d601bc72583e917ba035c65881cf017e2fbc67886bb03e231dc6318271007e2a1c662834716960c44033829501ee377453280570aee081c01080250cfa053c4eb829104a20a2410986ef0e161c3428e81d50a2a1ffc2828d7b033e0efc064832d112e06ac093857f059a00f4028882680d7012c5318a6700060184098800b14ca003403b8a6b00ae01ac03c81850ada27c40438099029e2a5403e808b03020b340408bdd01ae32c40e780bf17de33c435d81f118ee318c138803f150e33141a38b4b062215dc6c8865d065a31545cd834f0aba392c033829506ea02261f4846b05be38ec1b68297013a11d46e584f28103299c5198877122220ec19782111832269c497827a80f3002c0018a87009601846788cb114ce298c63b8bdd0262318c13881f1001a29945358057198a0d1c5a580bf007e01dc6c8865d0aee053c01080250cfa275c5cf80791b96180c06b81cf00ce2fbc35d829506220cb41ba806b1c9615b400e855d01120e6c1f48bdd01ae002c65881cf017e2fbc0308cf10d7607c45338a6318ee04c46318271007e2a1c5328a6b00ae33141a38b4b062215dc6c8865d065a053c01080250cfa275c5cf80791b96180c2ae870d0e1615b4035801d1c96019c14a8375087a014471d829708ea0ad43058081173502266fe82250b36038a040c7ff06d222f40a9817280f3299c5318589087d01ae532856d074e01ac0a3407797ba035c0058cb1039e012c05f8bef0006018467886bb03e2299c5318c770262318c138803f150e00345328a6b00ae33141a38b4b062215dc0338295029e377407b83e9073636441fa865d1c960cb42bf807717ba035c0058cb1039e02fc5f7806119e21aec0f88a6714c631dc0988c6304e200fc18885771b221974196857f1c960fa4033829501ee3774532856d112e372c30185751bc20adc00e818518aa2e6c30282ad1762108203bc03d087a110c0508077030206141668bcd012a31544f88a9315862a5428a823c80ef29941fa8e4b0aee0084012867d1c760a5c23a8575069e2e6c08287ff018222f416f8153075100f66fe81ec803b298c533874f006a002c63c8a2b0042009453281310cfa053c4eb877b0dde0ef445187f50a2e071c03e8969046611ec37d8b42801b000c010802514ce012c531806114ca04c433e814f0fe6003410386ef0a7d0036001804b14ce01840058a6514d615b4006891b0caa007472583a700d6055a00ecbdd01ae002c65881cf017e2fbc0308cf10d7607c45338a6318ee04c46318271007e0f1c6bd815d1b960cdc41c8bf309de02dc2ae83b9003a0684033829504e6299400d8b9b0c16160c15b8474801b000c0258a6314ce0184098800b14ca006c535857717ba035c65881cf017e2fbc67886bb03e231dc6318271007e20e45f984ef0622019c14a8a871bba03dc6c88125065a15fc0068e4b00ee061462a8d7b17360d3c66285751bc2097c01e4077801a392c5ee80d7001632c40e7804b017e2fbc001806119e21aec0f88a6714c631dc0988c6304e200fc41c8bf309de0c440a78021004a299433e801b14d615dc6c88125065a15fc033829501ee1fcc2b689d70ef60a441448b9f0dde1c343a689f500ee012c3858a590e1a000c0bc8a6314ce299453587f311fa253c0d581290f36032c366821d026a1294187816f06fa0dfc07d84bd0c3e0fca03bcdcb0c0615d415b847480d706040c2808b13e2021a006cbdd01ae002c65881cf009602fc5f7800300c2) (q (ReplayFast.packedGroup 6 0xe0068a6f0016000c4288a6b05fe2a32005cbdd01ae002c65881cf001a29bc05f8bef14ce2b4c6e5800310a211e427b8a631bba0fa453280170d72072c13e8b6518f2220443f89fd18ee318c0e6802f0f0609c41f88c55139629ac6c883f71bfa35ec236857709b218a41868b3f1c761b2c5fb83930afe29442ab84231c96286c1fa8de117e6180c0848784802f2994534817f14d22994533800d14de28ac001885114d6006c1ce829f060e05d401989b715762f444f5801701821c242db80bd043a007449985d6806729ac0018a690016299c0068ad300360e7418382ff1bfa15dc5ee80d71962073c05f8bef19e61aec0338a6507d237746e58c6304fe1e0c0a587891af60c346c883f51c9600ec63b8271007d006e0018a6b05fe37f42bb8bdd01ae002c65881cf001a29bc05f8bef19e61aec0338a6514ce2b4c1f48ddd1b96298c5f980d1107202e414a80b50d9615fc52882b7003613ec6c88d7b0f0a180c6f08a1b0845006e5358d9118c6002c533800d15a62f7406b8cb1039e02fc5f78cf30d76298c00182ff1b962fcc53280d1107202e405a857f07d2377403382950d9637f452882b70aee108c50d8de10c060b5c32e400d8006006c53283f1001a0fd4725400d801632c401980bf19e2000c4288c7717ba298c533813118c609c45328783007e035c0e78bef0d7600dc6e5800d1b220a945358577044a35ec3c286030aba019c14a8c0706ea37f452882b704fa11d4534810b10ee1d3c47280350b5e0baa01bca63001a000c42888fd07e23172019c01b14d607f4019800310a200345e887090e02262c48d88e48067000c428800b14ca05fc00d8a6b03fa003462e82050ada0bf422f8033073600f40f38c348067003453188fd0036000c4288a6b03fa317200ec6df12ca071c54f400d8036000c533800b0ada0e6c5328a6b06060bf44138037001a06140c08b9f011604bc043805f157d003600d8a6314ce00cc0988a690006002c5328d9119e22f7406b8cb1039e02fc5f786bb18c631dc1388783007e00dc6e582a50afe019c14a8c0701ee29ac17f8dfd14a20adc18182fd104e0fd402b856d001a0074022400d8036298c53380330262000c0058a651b2233c45ee80d71962073c05f8bef0d76318c63b82710f0600fc01b8dcb054a15fc0338295180e03dc53582ff1bfa294415b8045008e298c53380330262006c0018a6514d60e6c01b800d060e052c2b68537010a079c2a040478016000c01b803314d229945318a670262006c6c88cf117ba035c65881cf017e2fbc35d8c6318ee09c43c1803f1b960a9453582ff1bfa0fd47258067052a0fa46ee804b008e01ea025ca6314ce00cc098800b0036000c5328a6b006e36446788bdd01ae32c40e780bf17de1aec6318c7704e21e0c01f8dcb054a15fc0338295180e03dc17f8dfd14a20adc1fa8e4b0aee0fa46ee8d7b0f0a180c6f08a1b1762108201bc00b0006006c5318a67006604c45348a6514d60bfc6fe83f51c9633c45ee80d71962073c05f8bef0d76318c63b82710f0600fc6c88c070aee019c14a8897091235ec3c2809e806700dc00d800b073a08141cd856d0006214413f82650b9629ac18182fd060e27340a58a950066012c55d85170182174c16c8c3680972a545b489d70096023c18e832309f20aba019c2a30b3a00ca025c1b710b20c7c1928a90806f006c01b839b003629ac235800b04fe15b4102839d00060c1c0a5823107920bf44e6830301062b444eb809d14ca015c33e82d906dd00de001885114d60bfc531862715761d6c060881b086900ce14c80010ec9006e0018a6b05fe00cc00d891b0016298c4288a6718ba239443c88750eb600dc17f885118ba114c2b68303073601cc532826502fe0ba417f8851009900de53489f9039a19ac2f240338036246c531800310a208e200dc01b1bba2f7406b800b1962073c531883917e6068c5f7800314ce11e427b83e914ca1e0c5358d910aee0bfc6fe804b1b9600cc0b080d10212030c26c82a901be0a94365857f14a20adc01b8a6314ce002c0b0839b00060c0c17e88270ada172c17f885104ca01840bf804c806f33c409286031bc2286c07440339bba0fa40258dcb14d615dc6c88bdd14c620e45f981a301ae002c65881cf19e6019c31c86cb17de1aec5328a6902fe09fc13280370736000c18182fd104e15b42e582ff1bfa006c428847901a200cc05c82a50afe294415b80e71436378430187851af60c841958329064e0c2c4a58306809b00cc01e404b8016000c535830305fa209c17f8a6314ce0ec442888fd00962db407a862710d2223c443888b112224540e682c7173e26944298a2312e2063c3d289391529012e532801b14d615dc6c88bdd14c620e45f981a301ae002c65881cf19e6019c31c8bef0d7629a40bf827f11fa000c17f8dfd0f060fa46ee885108f2034431388e70172104c434888f1116301c196875b01ee15fc6318a5105ae0adc0738a1b1bc20d3c5cd89b516621e2200dc00b0006298c53584df0ada0c0c17e882705fe21441cd8a670cf6172c02581610e9e1fcc532845500360034183814b13ae19f4019844f07c5012e005800314c629ac26f856d10a20e6c18182fd104e172c1f48dcb05fe37f456885771b2203446ee8bdd01ae32c40e7883917e6068c5f78a6714d233cc13280670d76) (ReplayFast.packedGroup 6 0x1e000820514d2299453380030412082c165820714c629ac28586310306090c257853b0a9e125401c8b5105ea112c0fc834d0f6e001c09c87730251001e5348111039a1eda000c00314c6299c00080070ada0e6c532800914d62d1c180846b0a160b7c16c84af0a0200840a2801106c62f0c2bd83df0192022c0cd81310c360bea008c00314d60c040c188b5108500265328007073615b4000800307322aac0c1802b0b9629ac5a3830108d6015c31882d9002223bc246867d16a20cd4198803906162b3a003c00114d611ac001830114ce2aac44b856d07360d8c0c88bc30af62994477802b0a3e08da000c01d14ca298c53380030262065c53583010a1600045328a63003a299c098800314d6142c2bc8301032e0ec447e8243102e17442a3839b027e001c245848d09ae00bc0198b37178631bc506888f114e23ac50187bd1392070c30e827900e2203a003c39b14c623f440b89b702621c7424281a7005100062b6839b006a135c0008a630262000c2458a6b091a2cdc6fe813f1c960fa41cd856d1b960c0428584af0aee36440cb8bdd01ae20e45f981a304a60b2423c8e3b1bba14f43608cf30012298c3608cf304ea37f40988003027e392c1f4839b0ada372c53583010a1612bc0cb83b1136e2f7406b883917e6068c12984791c76377407580ed0bf21a8c63b838904561aec15480df0d960e4c3308017074230c40fd8037120a240c0038d7b0172003c19b8b9b016e15fc0e2855f0aea006a00bca630d4613044428319146e23ac4728c3514b207545bb864f0a3a0e1a004c009074230c40fd803b120623546bd8ab106b632c431c8bef0d961aec1c98b3f0cc22fdc2bf8a5116a6005a01dc17904ea298c098803b01e21a84208803714b217cc218403b82f237f45318131000604fc01d88470e22279c473400984ea37f45318131000604fc1cd856d11062eb461a803b0c961eec350869b0a3a0162000c363178600241d0803d14d615e404580c907be0f941bb81f704f20004022403d94aa015401e400987362f0c1b180030ada29ac2858301032e011c5358579011603241ec83df07ca0ddc0fb827900120112023ca5500aa00f201ac39b0ada000c53583010a1612bc2bc819714c61c7427582270d8213b42788547101e29e40cf895508b6112402a847d006901160388547101d01061cd856d000629ac180850b095e140455f837b05b20b3c045895500aa294a01ec56d095e29ac2bc895506fa0dfc1bd82790a0201c414d403b9c9611e471d83e91bba372c6c88a6b0aee298c3608cf317ba035c41c8bf30346094c6bd835b0c721b2c1c98661136e0b2435f8c4f19622fbc35d8b3f17ee15fc5288b53002f31dc25c800f173602dc00b4037940604d408e80990526231a01ac89d028a1402019c003091a122c53185d102fa0cfc47e83b1136e04c40768ba70a8a18d414987db067202645258033122a0edc26381510db208c425184b7173900ce53188fd067e03b42a289b7098223ac0d58889111a1b72017c003091a122c4db8a63090a00bc2a68ba68053000c535850b14c604c40cb830109d613c4121854711fa15e413a886b094629641cd88f11066089c407861c803b299c5328033003a000c27a839909c6136c535803d14ce29940198a6b0006136c27183b1003a13d41cc8a630ada06441b1857b00761fcc01580351392264c4cf899d01fa2e7c0658141046e11f40b68955137e289c51b805502a2125426381f712e22bbc00089150052179201aca650f060e6c5ee8a6310722fcc0d18c63051e299c019801d0242035c1648281007600ac65884d904a60aa406f81091b22301c07b8c7702220d8c2bd8003198a2f0c1f4856d14d615dc26d84e30902392c1cc84791c76377401a83a1006e11f46fe8b85072616b4330865d065a15fc5288b5307fe0a341e584a11cc61dfc50d8de1069e2e6c2b28052807b15b41cd819106c600ec5e1857b005600f45598289101e255402a8495011603241198687033e0234290403d832229ac00184f50732050411b8abf12aa022c02a8a548077299c5328033003a0d8c2bd839b178606441f4856d14d615dc6c8800309b6138c2408e4b17ba035c531883917e6068c1648c630502060c3c184f50732094c23c8e3b1bba29a467985470dce14ac46c82e904fe1aec4078dfd18ee0bd4154895502aa0a9c06f805503920c4432e8495037603dc1968041072615fc3308a5116a60ffc14683cb0942398c3bf8a1b1bc20d3c5cd81b9068a0f5a01bc3a108fa2454531811114d6238422188df006e0a245cf880f0c3a04a201bca63022200ac1d8800309ea0e640a0816d006e05dc4df821d02a21b7c0e1860f02d62f8c03f40358a462f945318111005623f40018481030613d401a81410076087401b80f500da213442786ed0daa05ac09e84a502a2035408f403b94c61fcc3dd811111fa000c2408aaf03862bdc26081ab12cd00de535846117f6289c03483c0806b0a4c13f8b9f13ca1c343858096803b14b429e85510006123427a83990cf60504535801d0006225c373802e803b140461a8abf05ea0dec16c80a5059e022c1a5801c80672994001863114d500be5318a2b00c9005e0e2855f08de11cc00b401d97662b3a00dc46f08e62ec400bc4a1029a0fec146400d8b1e102c0a78b748017000c18484ed0921))) (q (q (ReplayFast.packedGroup 6 0x29ac00585a7002a004c59b400b94d6169c001850b0572065c1028309000208d40c480dd0a8e12544c7800b07da0e4425e4009800e000432a80030a16298c3f9874f1456060c5b7835d188a1d6400b86f30416002200bc77b0f86111c00b824f03a9005e3828b68801f299400784390005003e5328a63001e00040ae8a66801f005c1d1843d00060c2427a805114d628f40078526802f15b41d1843d00060c245338a6b0a16005c0ac848d000613d41cc8a63000229a43f98a6b0caa246c5fe835d133e26742f28b9f0f6e06941a181410e9609840b6836b02e202b444e40178262298a007c0d30929001e0038a6a801b0f9c0644007802e000c0038a690b4a00045318a650c620d7c55588d90a12122c246851d0c1a299c007891b074a15645f0800d1466195435f899f1392264c2b68699122e317c523876b07361a943de82d1015e10bc1ea4007802e000c00385a50031001e0038a650036000c0c1801700020064013829f0ec9006600c8a668037298c00080ef0ab1001e00b8003000e169400c8a66800f298c3e6801b0c8223f45ca800704b1006e000800314ca060c00b8631091a298c53380c5009204cc0f18040803308fc531401780021112008c27f031a0d44295400f8762298c00680010caa246c4e78a330006130425886a3020214743f88885045a0d9c07f88f70df605ec3b589650bba107a006c7e10429001e53180011236000c4cb82388003001c006800114de29a45338a2b0e9e00b40018a6b14ca142c18084af08d611f41b08c450086015c53184f50306078c0a781bd077900360018a6714d6001c5328057053e236c235830103d608744d7800114de28ac0068963073a0b7c018827f040205a40a58a95001e000c535800708d60c0453288ef0b3e165411e400f80ea18c2006ca6700020bc2003c007000229bc0068a630fa6299c4f6874f04ae1c0c054400799e629ac0008a6705e2298c25c8c77196229bc5328a8f0006142c18084af09ea11e400683b1136e00446fe8cc5071a001c481824d108e220c12d844d00b606fc264868d1392254c29c872313fa25c449e40079b22372c5ee80d717e6298c41c81a3059232c45f786bb054a15fc52883e91bba29ac2bb80670c721b2c71d829700060c040008d7b0f0a180c6f08a1b08c6001c2618e4b08de0b940e283911736003c5a58cdb19ba20fc5c28241057604ec3f58b35089e099a008c00d136e29a45358a6707620fa46ee800114de29945478dcb1b2215dc5ee8bf314c620e40d180d7059233cc1788cb100ce18e43658e3b17de1aec25c82a50afe0a5c13f80030306142c18084af09ea11840528a3500222e146628483071a392c5a5865d0c0637842ba8007055a18145cd824d002e078c0a781c1067a25541878a37043a29740df4017800629a42d4843d072e298c535800d0602000417a8573150a076425b8333170e09bc1c7810712aa088c46f8114802329ac00185a908ed00360018a6b14ca142c18084af09ea299c531800114de19ec0a082f514562b4c008874f0fe6311401683cf008630d40068093000a0dec16c813b06d6310c51b869f0d2e23a409b84a90d46126c375899d12b500466628d91000229ac53280030602299c5698dcb17ba318c531883917e60bc465882c5051e035c0d182c905021e0c26c8cf302120a942bf80111bfa29446ee83e904a60aa406f86cb1c760a5c53484790aee005c0008a6714c620e41788bdd17e6318c67981091b220b5c32e40178c06378450d800708c6392c261846f038a31dc16b82dd173620fc1ac84d28023000c535850b060212bc27a8a6915120bd40c18461014a057c1cb843d0a3216a40b681d9040211dc3cf841d0d3a151c150880f03920eea006c00309ea0e6421e8c450dde05042b94007976238ec23c84c48003000c53180010b4a299c155800714ca000c0008ae5030629ac12580110412209c006804080232994001800115ca29ac285830103061d64003839b0ada1694534802b0b1a16642e587690022015c235895510860a744074011800600043ac8ae5000e0d5c72585a514d2299401584790b4637f41f48ddd1b9636446788bdd01ae32c40e78c6303a22fbc35d8cc50e5629ac53382b305a60a943b38a5100ce037c36582b70cc231dc2bb878315b619743018de114362ec41ff81e1079612847318e3b0efd003601c8b50800f000c00085a514d22994003824314d5001e53380030002169453485a30022001c10387b6800f38ec5328003000229ac28583010aee16946788bdd01ae29a40158cb1039e318c0e8806717de1aec06f8d9103061e0c27a839908f2168c6fe87590b1a16646ee8007135e2d1c02b8e4b05b225545c2837f001a31dc138803f180e10041c98661198a0acc5a5865d065a1d9c5288b5307fe07841e584a11cc61dfc50d8de1069e2e6c2b68c4b067a2d42003ca65000600045728a6b0a160c042bb85a519e22f7406b8a69005632c40e78c6303a2019c5f786bb01be36443c1839914ce298c23c85a31bfa1d646ee8bf3051e20e409c803f08fa301c5c28cc505861974196831b072631dc10f834f1bc21144528846907d2286c00340118006298c38589a10031001e23183ff03c20f2c2508e630efe0d5c725400194c600041058209040a299c532800714d6010409880098006060c3188c0116a1) (ReplayFast.packedGroup 4 0x2400184f5000e002c532818300020014533856d04ba00a45cf85e5040e10cc1cd8062800b0004533865500121fcc0028023004a007c0018a6514c628cc535800d0a160aec180835d13f21f7c0e9865109490036015800309ea299c5198023004a299453585070a16015c15d8301004e0dac3ef82250156114c057898918ba0334072899d16e1002e0158001159a298a004ca69000616940008a63005600240458acd001900265348a6b000600242d280070ada0814532826504fe00441508236801329a4001800114d60c04532850b0b4a15b4102839b00120fb41f583790015003600680088057005400140278742009c18a402984c629a2013ca6b070228c200ec6890b55006e2b685008013002438940198012017200bca8d14dd003e53f8a6e80172954004c0030012299c005874f14c6000400784d5151a21dc48d89f911d61994243400b800229ac532800714d215b4005891b10ee299c32a8197040a1d642858bd904fe1474150835d11ca21440c8823712a900265358a6514ce1d6455580010c62164c246800900810056000800f002a314c533401594d6001c532800114ce195453485a904fe003c537887714520c242858631115a16dc1b9852b096e057c214851d05420d7411b8370801f002c2d1800e802721dc537400b94ca)) (q (ReplayFast.packedGroup 2 0x3c00a8016800b0024001800714d611ac532805707360014000856d168a0fb43fd80190e0a0072003c00914ce1fcc002839b000615b4005800107da0fac003400b8de60062003c0090002246c53386550fe61a5451b8003168a2992002c00314ca0e640028a63000e002c00280210035001e0b682e90056) (ReplayFast.packedGroup 0 0x53380050002004c17780030b72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800400000004000840000000000001000a020000060200010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800400000004000840000000000001000a020000060200010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800400000004000840000000000001000a020000060200010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 45, 53, 54, 77, 85, 87, 100, 154, 159, 174, 206, 219, 226, 229, 231, 235, 250] 0x40008a40800400000004000840000000000001000a020000060200010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
