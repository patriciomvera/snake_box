import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16e2bc548a7)) (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac658ab)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da2f4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe214426811) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42a845) (leaf 0x120890))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x10e1a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a21842884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a815) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023045e8b1)) (.fork (leaf 0xea1a432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c2a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x79072)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1a433863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2984b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x18628c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762d459893)) (.fork (leaf 0xf21642b849) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x388590aa14c29051822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d62b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x11b806))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xea1642a815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19631461883)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (leaf 0x14227448821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2c45682d)) (.fork (leaf 0xb615c29843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1101df)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae1642b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c428831) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2744a88d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615c2a853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0x1c619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de2fc588af)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15e2b45582b)) (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215422815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x202304588a1)) (.fork (leaf 0xd219422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc53897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c22844f891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb215c29847) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e2b4558a3)) (.fork (leaf 0x1a214427849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x118a2f)) (.fork (leaf 0xda1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c63897)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6704e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe15c27847)) (.fork (leaf 0x13e25c4781f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121812))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a214426849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1622b448831)) (.fork (leaf 0xf21642b855) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39857) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be36c4f89b)) (leaf 0x1c22844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622b44682d)) (.fork (leaf 0xb615c29813) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61742d84b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2022043c861) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16e2bc538a3)) (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16625c49883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e43a869) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2b45282d)) (.fork (leaf 0xe615c29813) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea2d459835)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a214426811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2dc578a7)) (leaf 0x14e29451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d62bc568ab)) (.fork (leaf 0xe214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1742c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432835) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19226444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da2c4568a5)) (.fork (leaf 0xb615429813) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644b889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10315d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427849) (leaf 0x11a804))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa1742a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d62ec558a3)) (.fork (leaf 0xae15429813) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe214426849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2744a815) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622b454831)) (.fork (leaf 0xb215c2a849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15623445883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da2c45688d)) (.fork (leaf 0xe616c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1181df)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b61742d853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043f841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44682d)) (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d62bc5588b)) (.fork (leaf 0xae15429843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba15426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de2c45788f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x16629c51883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214427811) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1622bc48831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1642a845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1422744c821) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x10d1df)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29817) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762bc568ab)) (.fork (leaf 0xc214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19224444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2b45582d)) (.fork (leaf 0xb615429843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6a054)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21e42c857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762bc558a3)) (.fork (leaf 0xc214426811) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa1742a815) (leaf 0x120810))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (leaf 0x340380600a113c26048020))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da2c45682d)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d459835)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c2c857)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e54183436197a21efa1afc81b15250d6e27e8b2c86b31d0c38243578eaa283a1aac883110e2cf21a9cf510b363d4a0d9cfa503663e9a1a7c34f16490d4645e88bb02e90d3e3db8bd90f710d3657f8b3c869722e445b8174868f204c54b43438f2a2f643c94337925e0b72199caf915fa2cf2167c2cf165d0cae4cc88b90e9e1c12193c99702e90c8e596831f175e0fd218fc3f916590c5e0d9868c85ff0d0418842f9875e0ea40b942ed8aca15b4041859702ed0b8e59888ad05c32b9c56642dd848a0c4216dca27145a2cf2163c9d3058d0b6650c8a1516790b3e0b189af058f275c0bc42c3828e05240bb42c1815e0a9a15fc2b1170a0ab20b1cb2f1356058c4d742998a06143c14bc975141d0a4e1ff840502ed0a3e7e38fd68413082471042898412387a143c2091c3909de1048e1a84eb082470c41b9837234da139c1b91a6909c60dc8d3284db06e4698426b837234ba0e7c1cf1a5109a60e78d2684cf073c6924265839e348a131c1cf1a41078e0f18d0a84c3078c684425f83c6341a12ec1e31a09095e0f18d0284ab002c67d425183ea3292125c1f5194508ce0fa8ca0846307d464f422f83b6320a0f3c1e718e508b60f38c7083db07b463241f983da318a0e3cc5503f2071c623421f83f2310a10ecb1f12cd085e59280b10a0e04e210ac7611225084e21e817284232cb42f5820f87220fc2106c1a70e1e260c382420b827a2c92104ce150002385a102cb25165a013c1fc8031027900ae5928139005604fa100ca4f14a205d20fbcb2710aa2f3c42941f198f631f40f2c71b165d078e67f81a91a01073e68e8d1f034907366868b7d1a1d070e69c8d3b0383073440a8b26837334ac0d68d2c824b33ac6748b75197d0466669811919a9002e0058ce519a633540db800b03e607d46728125192a329465b800b03ea076c672812519ce332c6668cbf1966328c1008c92836f32a45b88caa824b33546698c8b16ca3232005c205024a07d465381f3193207c464481e718f207040dc81c3039e078c0db800b1faa3f4c604400b8016305a0dbc1b71849078e0f18c2e839f073c61e41c3838631320dcc1b918b907060f28c6a824b07d40f981db03ce07b465d8cbd195232ac6528c95192e322c6468c8518e6319409281c7038231146238c41186a040c619412598aa313c628812503ed08160fa81f303b6333c6688cbf03fe32dc6528c970403320c63d8b5d18f907fe65f8ca916da32aa0fcc1f9186205f461941f9838230d20fbc7a9164907d664d81ab193907ce0ed81f1190d076e0f981f503b6071c0e08c5718b231446228c47188230d407d8c3283eb07b463341f383ce31d20f8c1f103da079463441f183ce31da0f6cc5f000631820f3cc6d034e31ba0f2c1b903b6316a0dcc1c30372312a0e1c1cf038630ea0e7c1e3039e30b20f1c1e303ca3f4c7e88c0683cb002c60a41e3836e308a0edc1b9038e31220dcc1c3037230e20e1c1cf038630aa0e7c1cf03b63f447e78c0483b7002c60941cf836e30820e3c1b9038230da0dcc1c3037230a20e1c1c3038e3f3c7e68c02838f002c60841c3836e307a0e0c1b9184e07040e18fcb1f922ffa0e1c00b181907060db8c1a837306e40e08fcd1f9630020e0c00b181d06e660e81b796423062005cb1d181500260048bcd001506d60048bcb001506ce0048bc9001506c60048bc7001506be0048bc10015001e0048ba5001500160028b4d000d06b60028b4b000d06ae0028b49000d000e0028b47000d00060008b45000506a60008b430005069e0008b41000505f60008b3f000505e65918b1f167105de5908b1d166d05d658f8b23166905ce58e8b21166505c658b800a82df2c4c005416d960e002a0b5caaf001505a6556800a82cf29040054165947e002a0b1c96d000d05864ad800282bf25440054157900e001a0aac7e70005053e39e8006826f1cec00341358e6e001a098c735000d04ae399800682531cc400341238e02000a090c6fd000d047e37d8006823b1be4003411b8dee001a089c6f5000d040e36c800281f71b5c00140f9800e1b4c00240f7800e1b4400240e5800e1b2c00240e180061b2400040cd80061b1c00040cb80061b1400040c980061b0c00040c780061b0400040c580061afc00040c38d4e0022060c685001102fe3418008817b181400440bb8bfe002205cc517001102de1d2800481670e8c00240a387420012050c39d0009027e1cd8004813b0e5c002409986ce000204bc365000102561ad800881230d4c004408f86a20022045c34f001102260dc8004810f06d4002408383660012040c1b1000901fe0d7800480fb06b4002407b8356001203cc1a9000901de0d3800480eb05e4000407382ea0002038c173000101be0b7800080db0334002406b81960012034c0c90009019e063800480cb0314002406381860012030c0c10009017e05f800480bb02f4002405381760012025c07f0001012603d8000808b01e4000403d80ee000201ac073000900c60388004805f01ac002402d80ce0012015c063000900a60308004804f00bc0004025805a0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11e46ff422d88de383210fc21f04e2036468a8266843f070c6a041f983f209b4132825d1a2507e60e18d3e83e308c422f81f1045a07e410f847083eb19640fa453d8632063c14044759db63b7422484748a77069c3848704810b069c04680848a732a4c2fd8b2c82f706a4291818502f5116e593888508b503460d380d10156021222ac1a708a914de5808b030851115e0be84568a632aac1da858e8a5f069c0578084884b069c212436980020dc429083688a5b06a40e8819f02f500260048b1887471d341d1452b834e0d6219bc91d066d0cae0d3832a8a4f0c6c16e452599d61f34674451f89222ec4249451b8ece22a410645198f2e2f4c3ce451794162f74508413d827a023a067c1ab019d1456000895c836b06d4355451393622cba288c9ad165d143e00083688a1b02d4591872c8a1326bc597450180061bfa27dc1a902f506be0d7851a89eb06b440544f3834e02121eac3d516550f4e0be8032874f0f4c5954005800a0e9a0ddc1ad037507ee0fd8b268407080c59344f183521fa21aec00706b90fce1f98b2c87bb0f7459543db87b62caa1ebc3d7165513be42a8b2689d7213c59344e9836a2c521fdc3fb16590fc61f88b2c89cf2b4459844e395962cc226ecad31661136e5678b3089b32b34598413b82762c9209cc1391649135e0d3870489471f04592425f8f6e2c92119c7b9164907b600486b281b3097c06c8cf3024a33a46758cf50f9a2c9466a8cd9198607b465480f1195506de654876519550366251823319aa334c0db823319a6128c06c81ed198a32b4118845f03e208b40fc8471043e30fc5a88c40836f32fc66181b703d9036665480d91955134612283c386760c4a0fec1fd164d0ef61de83c302e5130e33c81a3039d03a607680e902e512e66b688891add12de2958172896b002434c86b2827f04fc592447188e2314a119c23319b90e761ce8f9a89670e747cc44a38466337a0f8c1f118fd117e22f8c8e89432cac020803507ad109e15c82b7165605dc1bb842707b9127e1d58b2c893b3dd42fd8f76893709fc5bf8282893317dc2f38b3a89133a242038e8a890b36fc47d8dc089073b6c4ec8edc890300ac0bb409f96560f5404f83d688ff225c120817908fb00140bb44799bf60cfc6fc44779b9a373c6df8dc11b662e846d5447593ce2cf21ecc3d9165510de59583f787ba2d3c1ec425595c22b6c59e424b965a0eac2818440845f0ddc2cb856883ff02c433c82a683eb2b3c0f9c979165d078e0e5830883b70fdc59641cf8bf210da0e6c17d0dbd06e6413882102e9050e4c1897f02e90466592820b16c6050a08bca0d17e62822005c1cd08ea06e40e781e71a36078c125822f0016076c0f981f519f633a467e8ca903fe045c6558ceb0ed631f208bcc83192e04646558ca919d633a46458c8d022e1e7c5924119994a324c6518cb919960464670422f845e32cc12a8125198d092e12a81250496332c671800b19f911d60e18d44839b35646ab84751a8e07346a4447583ce345c134827304c3070c6a141e784c211d41198ce303ce092c666447599f208cc66e8cd319aa33dc6758b7719d108ce0f38cc9198e07fc0f6c1c7195d079e0e3822f1969071e119847508ee079c0f68471038d11de0f88c8088eb117c648447188e22c9462886f3189d11c6627805b18a111be70380071c1111b672080051c8511ae72789731ca111a678783651e21119e7b583c51ed90e761ce8b3088cb3edc0da8fb884a33efc0048fc0849708bc65c825108be07cc64a422f849611940f8822e88cb117c64944639c6a0e4c719446196620d2c1938aca88bf322c05a8c8c88bb33a467587d90fae05e222dc6e710ad116600083b106e20da222bc7450dca1b7a22ac9890e1a1c12229cf510b423d4a211cb2f08462fd44d8414f964a04c40a787b8884726a4597415790ea055c43c441d884610740bb44519282200c43a444f8cf20f7c226c3d1089702a40bb43df83360f7a224cedb1dba27bc597444796622b2c5fa8ad0842710e4109427d80da019c13e4445951e2fa454a4443927a1eda220cb2d052605dc21dc04f06450276245809d092110de1c88584886b291c5248174886721445934431965a141c217c05507e110b63e38178884f2cac15a82b7057605dc20c8427167510ae123824902e510a60d082a6884f2cac2e4841b07b910961248084882f17342948564882b165c2cc81768823036c06f8172881b2cb41b283fa87f32cbc4d78bf113610fd614983d687d30c241898ba312250f8e4d58b2e87bf0adc15743d1854e0ab403d83cf857205da1e6c2c7091a0f2e4f589f102f10f262928a8c878f09f45ac8280878b1774595418b8b32062c2b443b98b32062c2b5421d96562cbc0b189ab06fa08721dac39116590ece1c485970b1e2e0c2c4405b80b62cb21d2c7db0fba2cf21d1c70d0f290e8603c8176864f2664193439f8e9e2664505439d9f2a3e5c5748b2e873721f45e8887a873324f41b7439787ea2cb21cacd731b1105066df82bd1b81023e0a08b248117022c0478278870726cc597434d95f60d321c0c707065506c67bf81b11f010dee5cc830886f3050c592413d964a2d8409e43759d5a3b0a1b9cf1b035e3c721b3cfa106cd0dbe48e874710360d4448941b383663eaa1b3c1b31f510d962848b2c86c30d843de43638616)) (q (ReplayFast.packedGroup 6 0x1aa672e8e668d4f3a4c74a84891cba15f234bc1b30b020d9c34e459f86ca0fc2005c49d0b3e1a9c6ad86a50d2e002a353c21f00151a961158d468d433c9c30a8f28893b34340c88d0e851f127459641f18d4207c4374828e8d432c9c595828f008e07c234fcf0504663c0a34ecfb504a11a5e0f380d88d231d6c39184d68d1f204c593468d81aa0724336468b83961a262f585c68d0f12e46a4468587221a0e2f585848d032004447887c806f072401b467582ea06e4339c75f0de20732338c39109fa1252337c75b0ebe05d2336c055006d040e32f8b2c806f00dc1e940fb820603ec12f466b96622c0426d4669960219ec24a46678f921f2c59e4663965e0df4330c71907c50d8e5e9838286831c8c29541d583aa0d041b1465f871a143a119ca25165d053e01d83d2825304a40a741f99102200443f41c7910205e209ac4150ad104a609a8129046504960e3812503f11976749865b9cce39f2115cd6d045635ba32bcedb09623b7232ac6790722122c5df84968b1b16245d7858c8ca32c94327c0b10271192e10084d88c9335b444b8d6e8c8f19ec26d46459b2a3672232c46514750f2e76d83cb1db904c609881290a11190e53884d8826f0e0c09b83e28c830f041dd81728c7f096412d81728c7b093412781728c7735b44478d6e8c633d0c1a985df1e923d5c31846399c460df4712414f829e142231bc4f102e918d67698ee8817702ec59d463395362a8459e463188e211a40d9858104c20d9c139462f901a20440ba462d9b3a36ca315c70b09ad18a61838b890619189e39284d68c4b1c6449387948c3b247430e4623964a03bc19d81388c4319ec271461f9232187640789128c37075c0ec8212832f0adc0cb85288c33208c40f817486270ce418946178a4614840b9461594a62cc2212c33f016a097a06ec43d01ba10920dec183037a13ea309c3d717520f6a308c2b901520aaa307c7150f8a1e62306c9190c17206c48946098cfe138a294c2af16ce0ac225bc529096d181e1c7850e844f2c9c2ed818f03f62e1c0fe42238446089c0bb4425815e0234212460596622b8c52284d88c07292c52681748c032874597437d86fa2caa2ffceeb1d9e3ac475d4407880e2caa2cac5950cc2163a2fec6790342161213bcf2b1e0e09da13ac2751da117d675b8ed08be73adc765459d9d1e3a92116c22d1cf115f67318e7888df398c73f446b88de11aa2bccdc51bb115be6e28dde8a7f14fc6d7455f9b3236ba2adcd991b6909ae1358d888387070c6b245559a9a35922a9c1c31abd11e66a68d5e88db11b42be8ef488db118c2bc8ee288c709d42b78ecc84eb09d42af8eb884eb09942ad8ea684cb099423c8e9084cb08b42368e7a845b118c116826504ea38aa231c4631cc908b62a8822d0aaa37c22a8c54f0aa6376a2a7c5490aa2371a2a4c53f0a9e36c229fc53f0a92366a29fc26b0a7e362a135c26304d635d2131c1c304c635820e1c2570386353a019c00f001a05f402a82f9006511fe1b28a3488cf223c11c847e86b3265438581a7115e1c941ac4381834e1c741c04465929a1cba1cecb0f1471071e0e3859c83f3071c66c81f908ce33c212bc1c704ae119466d41b183620e722c1c1b10b0511c623885828bdf3d3c7ae45ed9e9a3d722f4cf4f1eb5177e7a68f5a8bbb3cc47a045d99e623cfa2eaceff0511173e76c8eee8b933b5c77745c59db23bb22e1ced71dd916fe7568ec48b6f3a1474d45b59d0e3a722d7c2711cdd08266f282088b5b379c10445ab9b7a37422d4cdbb1ba116966de8dd28b4736446d245a19b26369a005c00b1b01167e0058d7e8b3b336412b41c78b3a071c658459d995a3312128cfaf04a109ce7d6825084d33ebc7d942619f5a3eca06cc0d91ad1087e06c8d66801703640058d6a83cf087c6a840d98b3a0984139826901b2079c68c459d843e35522c8c21f1aa509467d8825083673e8c0d9439d9f260e722c1cf91073912ce7c784b28b033e3425941b19ed206c2238cf67036111a67b1847088bf3d8422f42899e1a0a22143cf0b050d0dce784837308d23c521b9c3731e4115f676f85799d9215be75a855f9d46156e74684799cee11b62318e6084e338c4138426d9c5e09b2133ce2d04cd11ae714826488c709d4235846d1c4e118c71b446d88da3912235c46b1ca508266fb820884bb37d412e42319be608c2237cdef045909d62aa827508de37b423c8dfc88df11bc70545559bae154e6e185519b5a153e6cb85499b0e14fe6b8826b9aba098e0e18d4a84af33bc0fc41c388ce070c13582631a2233b412b41c3838634f2233ccd708cb32b466041f1988207c2147cc3f03e10946147825108ca3ef2128c2511f890a3e147846708ca3eea233c2511f8506c60d88f7d08ce3dca0d8c1b11f0d11c62388f7b08ce3dc2238c1b11f09117e22f8f7908ce3dba22fc1b11f050a2614484691e310a261b98f24850f0a1c2348f16850f0dcc791427784ee11a4789427786e63c7a138c27104ee118c71f427788da3932138c46b1cb509b6136827108c638f2138c46d1c9509b62358e5884cf099c13684631c7509b62368e4884cf11ac72b426584ca099c2318e3884cf11b4723426588d63952104c20904ca11e4702426588de384a12ec28904ba11e4701425d88de3842118c287046211e4700423188de383a116c277045a) (q (ReplayFast.packedGroup 6 0x13be59388810fee13ba379c2810ed2021c149405b8de6016c59246398c7207323fec981165d1d664b2836286130c6c07183088a6b1c543e2879a8a6714cc29a87ba8df726042d54639808e2caa2eec96f12e20d2a187c30916de0c3a2d5cae30a5916962d585a51b7e37046db8dab174117664b88a8e802b004400a8213071613f4245452d966213645f784dc893b1d643ae82008903061c2964373964a084c27f809d090100be2b4820303fa00bc20a428985120dca133c2890bb108c61188266843f087c6bd446d81b235f21b9c6fb0bb909de37d8f3c84e30dcc7708ef883e309dc31c81f1093a11b2136c26d0c7209c473847fb84da39b237ec26d1cd50dce1b986fc850f3bf414347bb81e61eea3b5cb2f0796225444884748e9703c43a58b248bf717ec596476581e21d94592432d865a24bc593476381e21d8c592460395c6180a2a5c54b0a9a1daa375c7470dd51fce27e83650a0e1fac59247a392f21e8a004caa900111aee35d8b308d5f0ca4357466d81a619b236acb2d072217ec2c243f787ee2caa313c6f10da9169e4c7862688a73d447a984530b4d00de06f803684b7096c079843d0a5d1fb62908439071e1162309c613165515562c8855486571c34393832a8fd7286c3a48a0e8fd325c44b781748fcf0e7c10047e58bae174c59d47e395ce136a3f0cb0109b51f7e299853502e51f5645584d88fa71ee431247d196020afa3e7cae316611f363aa87c1927222d430e467d9df60a1a1e9c67d09b90b8e5988a5105c50c7602b83d2862b0c7418a8b3a8f7f2cc44b8820109c519ae3358b308f7b291457184dc8cd725e457388a50cd51eee07a81728f731ba41ea47b7964e1b9427546db8de21b6a3d6c33b057d1ea657984e88f472b9c452872c8f43140c26a479f81e613ca14bca1b052d1e7607380eb02e517562ea85d884d7098c13583950456356a1bccb25027e2d541bc405380a6017c13f478f9dca1e1e37e8ef706e51e0e033806d04fd1e06031806904fd1dfe00f801706760f423bec799179e1e6a0e3c885038d054e6758ce902a61b14592477995de13a23baca1b14251dce2cc819b0b191d5e3ab8cab024a335466986c501aa32fc12b4771964a0cec09f476f838a07240b9476d814605da3b5c4150ed309ec03282808ecf36cc6e4475f94222f6c504466195ce1982004c94900110f3e15b83ce8ea32204400887c8e8b262c4c781748e8700e41ea4307861e2dac1834741965a076c5d6839686c30d84592466586760aec33280b105591cfe0b9841107a51cf640886e50399169e2d38b3a8e77260439cca1b14151b564088456885319e421444279b7e1b546e04317895e0c5a1facb2b0b960fd211fc4270b962caa11dc23b047e2cea39bc4e51675128604f84a102ed1cd637d8f3a8e6706842c647318e2a05e2397c7690ece05d209dc13916d204ea396cb0115a912464b18174891f12445d6848e8d6f0d9451786b71649109e2138b2a8e57013c09e453b965e04c429d472592361c643ca44278c2600fc2134723881a283a390c003095605da38fc04303f90fd659583ad07e91c760c3827a87ef028405183f68e370abc5b082aa8e2f0ca413d4713867e24e405882a68e23052c1ae405d8416017409c46278eb6189a385cb25028e029c09f42419ada35bc11c824102ed1c2628387078162122a216c7c50859020613d808104fd1c160d285888e07052c0a68b3a816f02dc0bb44eb964e1fe454f84ea8c3f24f430f47019e86177c23881b31e923d5c234858106ce1a7237fc3770ac51a86593818f0d3f00ec0e481fc8cc706b40bc4631965e2b9c3314363965e0d8c288428f851e18c22eac69f0ba909de350869f04ed117e147845e86e71a7c1b94591893a1642235c63908d5099e31c826684db18e413645af8c7216ba10fc49d043d079e24e81e6838707c424e81c281b3127406c422d83e2127431c822c8a7f12740f8853e8a9312740f8854888c707c431c849d08c509960f8849d0c720994752455383e212742a94551893a07c42a8454f83e212742a78dd884d712740f8826a84c712740f8826284af12740f88256824b12740f881248b47002c2d145a18016168213ac49d0c7207c413a4471851e11c20d8c28f0361160e147858288d30a3c23445dd8d4217722ecc6a10bb10a1e34f828685131a7c78082888dfb1a8479646fb8d423cba37cc74d0ea2080237bc1a109f51bd619d85268b7316e41e28a908ddb05cc109838f09151bae48d86d08dc707f401782028dc307440e981728dbf05dc20a83770acd1b761878b7306211b6e3a2882703991b660eb81d902e51b5e59385db03fa010c02383428d9b05046e6445b964e116c37388850d991b56484890702f11b4e1b28a2f165a0e4424541af8d7206bc59d46d1927a209448946cf930e26240ba46cd97c210ca113cb2700860ca4113466194361982365cb2b0072184a364c33f12820ab2256c4a5095a2cea363cb2b080a00fc1ed43b787620edc0b946c599d61f3467446038c0605d44b18a668d870ce418746c18676035418646bf83e2127413184b907291af650d875314151aee52284dc8d7310042018b3a8d6f2cb415c82b708821ad6149838707f51ace1be81e507c5026e04d83e28d63024c15c82828d5f063c02185db040d1ab673a8b2d1d2e3a64355c4891cfa) (ReplayFast.packedGroup 6 0x16fe45f80f10d7d0a3e461828e8b3b20b42ce4549905a16fa1bac82d06e9070e07881c2845b03c445f822c8a7f03c445f853e88db03c445f854888c720b445f80f108da118a2a9c0f10aa5154607888bf0aa1153e07888bf0a9d04960788124872b22fc1ca45a3917e168a005c8bf001636446d34275905a22fc078846d04e906ce46181b286cf230c1b348e9905a3aa2473c8bf1b1d232e45f8d8c919320b4755471f8ad21c7c017476d8cb2136238fc5770c211b1e49e86978de2201a2c1ca1b0eaa282a2b7c03b006506160c284fa81db00ec07680328327064c27d454b8eaa244a05dc569017602fe2b280bf0ad1099645f882d01e239d413244259186160c34b436f83360adc1ef8425055503f659780fd06de2cc44b7897106a204121c7c00716750dbe3b180e316621cec597435d953e206c547410796560f1454f871f164d041659889810c0903f60838b3101fa036c06f861705f60c040c386f681fb15bc08280ff01b6037c30b80fd01aa2c9417d82f105ca1d8c208838f16562cbc4c08b2d05f21db436383d507fe10042eb836f0a96024c4658293031a159c32c826f0c9a191c464835d0932163a2b7c56f06020bec06f80db0c2e061c37b456f88220dc45954105820a036c06f861705f60c0459583710822061c37b45598ade08c21b7c8ab0ab2239c4298b26820b0dbc5968b2b11d22ecc08283a691d30dbc08283d4919f2c9c02188ce91972cc445a844e8ab32cac1ea80430c3e2c9a1b7cb3106de156432c80db01be185c06a8b2501c60bec180876311da2cbc4738b271196031c06288e891970004465835109b2080449e88ea91db104437b436f81b6037c30b80d5164a038c17d82e50ec62cc44738b2706de239c593818710a609ea1b7c41100022cac59682f90d8e2cb4597893d10a6152c13d819111da0b5c47788e9018a0dba477c8bb14a2183a476c93d11d623a445d8a51105523ae062836e91d31fa439d48e78bb62caa46dc3c5151d23565d983a691a70d94517848c91a32cac0bb829306d60f6a467cb27030a23362ed81fc91972604597460d9276227c306476d96560ea4309450580d600c43b641ed8a0a07b2294c1a30a51021e0438282919301e42c448c79656176c1d348c5966226043f148c39f3a19ec7cf45a1917e363c2d044779b7211da29bcb250a060cec311805502e618fc29b42d7834a19ec2c642d385ae0b4c0bb48c1965e25d450d8508917f360c1298d848d9b36ac6db86cc915315b45bf8568912b0f3c24d469d94f63d7c6ca85a3028216a410485af0b6e0dd42e1859101b2363c6d08db71b9a378412e86fd1d023a5c7558ebf1da63ba433e82890bbe11c40d9869d06ce16042348f571e921cd413b8f330f0e2a7c772837b1d9e363475d889b112a3aa2453c0930935228639a8f48913b0cec3ce830c8dd315e423543f5965605dc01f83f4808f1ba40238b268927124c5b38494913736540a08d9d0ecd1d1619d80ef0c511b3e0c783290d6114560ba87450a290ac63678b2e84c703c45928cd30d8a098a12bc3cf056106de12b80f1995232ac0db80f1164921566cf8db310a922566ee8e930462196a426c0b11099224637e8e80910f05cc057848a859b0a4c16686b884af095c09286c519a921de0f28510905720ac278487386fa1982438c377045e2dfc2b647e78d7a1f9a28fc0a70a3d198e25589eb0cc51c1e33c870690df0e4433c8708883b3a2420e8e8a90db08c46e48ddc8a3f12c428f42dd86320b72431c86309c521ae12286dc8dff2c9c18c818f0a7a1b8c1018769010e105437f81768cc319845974867965e1c64433417b834205ea118c46d046107c623681f088d711b4235425d88da09722d6c46d0b5908262368208845b11b4116426588da0992433c867165d21a659781e510cf2b9c1f14865898a132c245486397da1372430c42904b1198e331817690bf209449e887890bb01e403b820290b72c94396c0b10ee10a564c6872c85170a54145849a80c31254030848a86270c6418946ad9d061ab2170cb3113020b8242cc18d0b3215aa42bc4831d8d19166e68477090a1912001c6570796000c20a485582823722398c731165d214e455861e90a3024c08a42ad86760ab403d82a68d071a0c2f5807d80fa163a427c2b705011cc639882ce8eb32cbc4e98758909b0cec153484980d20ab2423c0a50efd211615d82b51675210e0528378841b22bc106471b856e066c38d48418bd614e20edcb2d07f62d540ed483f915a22bc0ba44f58fea23d444084f4907b2cb42fc805907e120e62768736906b176c59545b18bf616c4549460f96621ff427145358a6a2f3c30748319662291437d446d9bd60cb46f440d988da03644178d6281b303646bd482f9ada35bc5c88d5a905b3a8474f8985165d1e064a0878090470c6407781cb09a1028e5968385092a028c18f481f9656172c1b883d4903b2cb402c850307e11e0e38684d68f0303bc59240538f021e0c02980ce90332a545f38a8c902b2c9427f802a839f073c2fc839110232f0c2c3480d9eae3b4c7a48ee90cfa1cd21bdcd490aaa2c9c6bb8d790456356c23c430b86f60c2a39ccb2f143a14220a1c1430e71202e59381890472080a404c765064e2822403c1b910e90c4e12283128c1724ec3a3860a900b1d1c48947ff9dca3b9c2418ec70be5)))) (q (q (ReplayFast.packedGroup 6 0x22a40be85750aee2cb431e84fd131e071408f43e181222cc41f08604889707240e2826a87c322ec45e87e886df02fc0488b3116562c9c2c1875514362cb44b9896f12e225a41c8894306a218142b9818f06de0f843028b27031e0dbc18c86eb05560acc12282ef089d0f8659283e10c2a08040c588bf0e1a11044c3850887c3063c59884d90eda22fc2b8856286df08bc2cb86150eda158a159c245164e063c2b9871f0dfe18543b642ab8c0a2cc4459857b040222fc26c423b8962198a118cb2b0086240205fcb2b0bb62c9a05dc71b06dd02461228b2d0bee2cac1188b270086181c2ed83e109ca13b42f38319108a19e40e48091165a2cac1188b27008617ec59886071052176c1f084e509da16ac52285a112e625bc4b88437128624bc1ff844f0662248424c4091831e07ec04886790afe15ec15586168123062c45480bf045e02ec2bb823b0122112c15942ab815e0aaa308cd771195181e5958b270462010c18c8607031e07f21f0c3e107a9181e59585db164d16865488bfb151912b61db860684632cac5938b2d07221fcc33c82451322197c4c88b2b165a122472f8dd51a92079c06c85a111ce32fc0db837b1196368c2d282090b5e39d42db84ad0d9a378412e86fd1d023a5c4648549048a19e46d58f891e8617e46ad8479164e3d7c77886bf04623ccc1a9818f129624cc454822f11d215dc32e861112991afe7788991095a091433c8f8916623d0c65f81b71a922cb42fc8d5b08f20dec4658b2706323d7c35f880b1e66063c4a5871e8d7f286c39d85170eca264c592465f8d421fb4135859d838a05ea135c213110d08e633c81830cbd08c64148ef1028236ac7c48b311e862cb459584891cea375472f8ec70bf63d7c3028a45151a2a4c4b8896f107e365444d83531bba08c432e88e91d823b4c2e785ff0cfa0a2435f82770f0e1ffc2ce857d08d615e42af83951ada35bc31d82390e4209ac758480b964e2cb44b789711de22cac2448e5f1baa35240f380d90b42239c6d185a5041216bc73a85b70d9a378412e86fd1d023a5c4648549028236ac7c48b3106323b1c7af8605107e365444d83531bba08c432e88e91d823b4c2e785ff0cfa0a2435f82770f0e1ffc2ce857d08d615e42af83951ade18ec40587211dca3b3c75d8eb093270cec188494b96562cb42448e5f1baa35240f380d90b42239c65f81b706f6232c6d185a5041216bc73a85b70d9a378412e86fd1d023a5c46485490cf236ac593857f0ae221344a549919656176c59344ad96622cb43f985f70bce0e445958b270b56063c2ed86a10ae615ec454818b117e15dc2968a51095a07144c78a1b0fce1fa42ee874f09b623943c144ad964e063c59585db0aca194c5968391063200bc12282b901520acc256848c931f2cac1d58213128602da256c3310959262e3f682130c7a047a2bdc6150ae214b432c85628ae715ec2b988a88b572cc452285aa92973d445928cd312661b14078894a930f029c258848c8307060c37b465f8722084c32f8886930b119c6b7497f81520aca451c70f114525f674988e892ef2cc457388af09b125b6049827887c30f841d34419883221124b5c4790729123e02f806d091d1cde59586b90e6d25a61b283e7141e18041ed49678e9e050a39bc73707b5228e45186908deb035437a49619db63b7447884af094e08ea002c3ff0009257e056848a916722cc475495d872a367a4adca6114be0f8a4acc2450a79255e1ca855e92ab3b6c76e86570cc5254e25983668cc727c433149519cfa3b3c3e2ce930d4f23a475d44a38d4e23a2098cb250f8a04c4251494f863e1414246494b91d221544a541ab9ada35bc12081ab111d253611882411bba0e5442a494b928a1972350cb2706321a8234fc69f164d251e01d81fc92673b1c7608932928b37741184495872a367c6d940b7892a018405b49439656010420283d8926b02c415649339da6173c2ff85d50cfa177c39a8f491eae10962348424925f2cc441f82e0924b057459d43db87b62caa491c65316752486122864d057614f248fc38b0a1d24260308292920f197447443db87ba2d4c1ed45518aa211aa017cb27031e00ba197c32f09590aa619f89390e262e4c05882a88fff3af476787ff1d6100ce01c8032827702c409d422d845a09942ce890589123972481c57d0b39240659584df07a91f565988ae70fa923fe100844686830d2c1a048fd814a05da27dc18709f505463f4873a819f054425280ce91f72b6426d48f986a21b4228cc6e70f8e1462305c8b50c1513c640184f089df2c9c4098a9f09dd23de45987268e87137c3a148f59272244a08cc703023110ce59388850dce10ca476cd5b11d9047608e87988cbb39d45968b2b1cbe122432e48f394361e52393c7270f0523b62a988ec91e3195c0bb88ef9db612ac76e48ed872a1a1c07846a79cea2cb47348e7d0d4d1c8676d8edd0cae1c841e548eb8e1a0d0244bc7590e61223e447889702f11a0633f84dc85a736fc1698dc082431fa45178a12823f060c27d411382361e6c089811f10f1046e08d812110f1193e27f864e84071a043a88202873b0e744b448c3833606ea45fc18f0d3920b676d84a71db916062c083668e0325d451787ea8d3b1964571856484d720b445f88c30d3903c645f80f104d507c641680f1117e07c235fc8c30e01) (q (ReplayFast.packedGroup 6 0x106615b82b90832106c2108176936b2cb438d89b382ee0a4c1c381da908b26043f5440988122112330cb2f13021982047cb25028e023a056c0ad09e5105e0c7841693630b2c14049af97660fca18ec6e1063919166ce86cd1b7219123ccc71914361e6232ec7490cb926b602d8210935719e424b49a984261c1a4d3c415118705dc1e788c2934b13f41c8806093472cc44c084d893372a7c547400793ce05bc4f78006871f0e3c76d499584260aaa2a7cdab0a9d264e046871693232cc419384d88483090425c8b26931f22d4271498b8636091436044259e8610922e6c5cd0d15261600b80190036092a4b4c415070e163a4b3c18d0b32159a474c8e900a5257e49e861c8e2f063c38b495383ca144a4a8c11d0be5253e216877c929b0d4426c494787fe251a4a5c3750b851a9e55286a6881f1c343be42cb87fe101416542d1879e103c422422384460882165c2d10595251e1c283fa8cef2cc445582e083db19dc0f64053879e014c0bb419f833e084a402c91d10091f8659888b50fc1014602883968fc70d9428183568f7b2cc445587e285ab1ef45984283811a0a0a168c2d505a205da484cb2500b20d2448449338fd2284a029c09300a524ae0d182a68ecf36743b38944924b155425c861090872c940a38842922f06642cc858c91d30adc4744909964a141c09d48f780a223d6202874091d306341e348e789fa1352467cdc904b912b62568172919b185454648078dfa201a464c1b71191232e74b8548890b1ba4242841e9193155430844af81aa1c2a1ddc3bb123d0e3e76e84af071d040e081817285bb2cb473a848905b9226e49c8825113522ce54a8a91104e0802451c3190c7a0c3a128ce6712a106ce0d982509137246c2a5408f814e023a1b7c36f19d5223e77282868c0f0ce4303488d8a7e0a1a445c0d70f41221e3fd8e8090d73b9c143463789ca211230cc6190c6d001e0038b3c905b208c0bc40c199d60e9467440b981720302139cae31661098613082729047222c4468b3c9017049423c48079d021ffe74b87268f8702ac27946c3837e1b0a22fc70119a906c679c8f451eb211a40d881b304a2254c22f83531ea91e9676a8ee8847b35b411e8d6e86cf3d541b3441f9b2a11b437481408833211420f8418859b19641b142cb859a0b2c35c4795803e1e2e05283d08f0b03dc07287308e9b1d3447b477b930a35b20c1c1c503051de640188068c1735b44478d6e884b09dc7a483531eae17bc21242958bba0a521a0c6ef10f1033606680c5068116b648e860a884f031421344818a460934240426d8b5a09b2104c20904d916be2d685ae84d308242d741b3836609a2130c1b304c1152646485488e572324760472791923afa10fc21f11cd036606c88e684bb378c12e46759af2232a23ac7e90ce9091e23a8b308307091c0c1472192f61c9a38fc6a310451bee3b088528db71bec598469f92561a7a069c983114500ce06980328b630f142d8453f8ffe2cba1f0c1c907c111ae29f846a8d8f2c940a4872a8d7f023413d40d1811a0342287c37f0a1d1a9e5118778862706fc189454f8a9e11aa34fca230f510abe153805f055d15666e48558883310641e7466394422cf232eca2f141d181e18c886a8af31d3c3a9817487df09143a243ed87da0fbc09c4395872a156a29fc53f028215e223acadf09b9048650d874902410e3e416838f08e915ee27e865486f70dec46545779d2a23a22bac4150b1915c630a87d487871dbc1e1456f964e0c840e288ce8a1b209447a40c181822cea259cb31023e14b2253c1950b1911f632e86a688970e44484442b80da12320accceb02b233a21b3c1b108be06cc259826906ce0942213c0cb12cd0f86075856e86df33a40ad892485df0bbc235413b82762c92164c041118d04ae095850c82e3059c0b887a508fd0b166df8dc1084e0b24162847c86b736fc6e082c9058a0a4a1a6c2771e910bbe4ab8578823712c408d8662823b397c5958b2d1cea122448140e9823a1e5200acb25016213fc33c8b2d0722005413580e900aa0f044a7813c85bb39f44be42c186760b72159c3c51521046608c8b24855713fc4af42399db63b740b7c4a7095e2cea0b5cb27008623320b2c3c10d19047e527834b11d60802076cb270bb61a7a05fcde104b902463508616805f2cac2fd8091017e0dbc076811f05662cac1b7811f0fda02fc0768b31012217ec0178825012100be5468a910c2a293c24e82ab166222d449d891302de2c9c45f84db063222a42bb8575031e15cc2fd82391166245c01781bf0d8e1bc436d88e110f21e2c3bd878502d614243e18165069900be3508b27005e262c1ad8060855722a42bb8573164e0c641558570856720945468b27164a1854454857503161fb42b982b30c2a22a42bb857509fe15cc59383190d4200bc4c5806085672c9427f876f05de0c0421e80ad102a02da155cb270d4218f43b782ef058108e659888b50555047e07680910bf620942d040ed86de2c9c08f8b25165a2cac3f6897310de10f43b7886f087a1fb427f80ed0c2e10ac11c411f965a02fc1f08b2701220dbc08f8b2b0fda15cc1c884fd089613f41c88b2b0fda2c9c0c785730566094c0bd826b0632251a159cb2706321bac1594571964e063c2b981fd0e3e00ec215411f96561fb40c78573166222d42bd82ab0316) (ReplayFast.packedGroup 6 0xb9450d898100022c9c0c78171164a1bdc59687f3001203d407984c1099a06a445a890d11562cac02081f30dae05cc0f281850302126c145828d013a11320d4cb310ec603f450d89810012133407980f502e22c9437b8b2d00020c0417d82e5020a2cac593818f0bb607cc0fe86e302e6011c0c2872510ba08bc37f81770cb2191c4d24193805e163a004c76301fa2cc44c08171164a0004593818f14360c0417d82f105ca1cec0048971165604142ed81fd0dc6011c392822f0dfe113c08f876c82e303f459880011302286c18082fb05e21d8c17280ef0e760d5c004897106ca2cac082819316562cb42408171135d064e4128b271662063c2ed81fd008e1c94371822f0dfe19643b684db040229f433d83a30f061c3429d890b016a044c0b183d1040605e20b8c38d0f3900063b18b3101fa286c4c08001164a03bc39d800906ae0d9459680e7123a0bec40787c10162244c4b88b2b02561efc0a882010cf606a44d18713055a1dfc3ce81a505260dfc1b8882b032216c434e412b8f061c344e5877d02e211940954009917a22ec3f4400196620c0417d8763032603d4079800912be189c1a880010c5e05ca37bca1b145e1c040048a1283272cc439d897112de0e620c0c181032507364b881cc8c5f061c37b45ef870e10320d8c5ef036113c631784f08bc712fc3008516882f0dc420b45938bc6164c2c541f386e2247a07bc01f00422cb41d68293070e17ac0ed40e581f2039407b86590e6207cc59844d78c2e1cca18ec81306f5037e06f803906390ac60f282b109ad0c964b78971125d06d619281b4833306640bb413b867604ea285c201166112d628584b491ef2cb4283839110791ad635a81768e530c6c31e831081f71ca407d48ed8eca2444188489b93162e3437a44978722141c24b426b8cf209aa110c34900b2088243dc0471655215650d870d129d20ce1c885fc902b27044b547cb803e005c122844e8f9306dc47645bf848a0c6c35840f18b7e03c459342eb87220baa3c5c8591752259a3c2c5fb0bd620623aec73906fa0f521b0cb250e9228bc1b041f583ea2cc210fc21f1ada03640f38d491a8e2e3c6b7437f86fe2cb2256c213095904864ba8120863b004418e474d91561baa356c94716591a9e3a3895e8cff23dc59645cf913e226a2d3c0f90f09139e59884e717f21362295cad316610da61d48368829b26640a644fb925a1a9a068c24901a113e64bd874c89a724941bd44c78036005c12043bb8042007412042eb8cf2123216fc9990c550ade1c48588851f2cac1d58b2c850f20cc43d428190262a4213ac37d0ac509ce1fd802d07e1097659280b1102900260048b2b165a2c9c266897306d2060c3dd4041965601044e941d78e3626143c5824a8053263c59840098012280c3ae89d501de2c945968b2b099a0adc3dd81a9166205343f440099662280c3ae897112de27540778cd3164a25cc0048a871ebe2cac2668b2d06d2080426984c70982038c07a863f0f7632fc0eb8ac10cfe169c01441d78d8a06845228f33040236ac092859101b2002c5968b2b091239d472f81410306120427d85a91a8e13e46ad830105d6249442a84b91baa368c366825d128a09a423586fd1cce16dc08e84a30d5a3af42a4872b1daa173c0eb8ab90a5602d421441d79b5605047c484db107e365413a8eeb04ce0a3c14387348013280c00484dd12e613345958b2d13aa09cc33f89f90eba03bc5928281098e13043b280e301ea1df43e587c90f7618fc0148afd15f218cc0d084fb1026075a143c2871dce3ac42314029965a2cac3b9844b03420e4430983230b1a00a405b41d783ae2a4a139c37107750026501875d13aa03bc5928b2d1656133426380090cfe2ad44e287bb03521fa429585a7016a0e44245400993f21d744ea80ef164a0a045968b2b1402134c4b9876501c603cc3be87cb001209cc597400985be29ec54585cb165e00241b886d90d11002656c8adf0cb2159445f819103ee00241aa42df8eca038c3be87c90f962cbc56c8813001218cc549428185be0a0459842df81de2c9215bc38b08b10a065398a7d13aa1d744fc8a0312e6275c4ed8ab505020b54597428193ae25cc50189f90eba25c44b789d514fa29cc129883f13b619645968b2b099a131c26083690f76061c37b82df0ed20a0415b86df0526184c014832293b7038c3b2877d0f921f2c59584cd098e1374274867f0bf62cb43b989d1154e0cca4ebc75d13aa29f45968b2b099a280c26384e30cfe27143dd81a90fd214ac2d380b50722122a4eac0f501e6185a4e9c4050c252746596844b07220fea4e6c5fb152523b647684f8938b0e2c22c49c38526270a4a6c94d1661270e596831f16ae0fea3aecb2f0e1a1d7459684cd0fd22cac0d487bb06e20eea274c92d09d11d7607980f50c2d162e2c78b850b15110e59286f10eba110a4e0c3bf165913ae593892709d5173628e86a3077e17324ddca9f164e010c59549af965a17e402c89af10790d76522835c936f2b8c4d144259f1210921b4c38d06d125ae59684fd042125a630884b906f513e66ad8b271a8e12e44b5407d80fa1612164cb2b080a0b220a6c8b90d2104fe592814d09f204fa341c96902ed10861c8868285db05dc1bb82ec88373b9c3c3437f83b60e5c027805502ee0dfc0b943a18e36110201ac0350741))) (q (ReplayFast.packedGroup 6 0x18241cc8253117a36ac19387e9149e050428387850b5216bc6e68db71b42087c6ad80590266068c1918681044219640f7412381aa0cec29340cd9a8e0dec0e081bf1ab6087c00580cd1a8e07146a481c1024a334c06a8cd5127a2474181812309be084c3d041238a9614ac59740cd9baa09a42d28da11b2a05042d48dab024a33546a484c10a9e2cc422b860d0ffa0334091862a8c1b00c45974457824a3354378897108ad15f6100857c8a9f2294598452b8a5622f4598452b824a33543a38b31090b22ec0a8437b875e12141bd84850b22036400583af001a375406f8d5b1ac625a46d185a50b5e191436685cf1b290dee134859101b2002c00685a51b460dec06f85b2890b0ebc24281250d1a334a242c12519aa13041d7800d164e351c0f380d9090a036400583af001a16946d180df0b65121613485af1baa037c2d98da30c8a1b343068d948473147428742378cb214aa11ac961046a08dc11c446d88da12142a7408981120f1a392c01f002e0c6c1e78093048a126a38fcb2501aa0cec4214713950e0c9237bcb2501aa1b1a018cb3104020b82016c02d006204f2370cb250162141c1bc806b05d51b5e3fe8b308afb05d43f784f08aef15dc73a857c8d3b137c445468981a623dc592467386e2159232eca8f12e6083a325c8b911d50bc651382f08c5f000447341ef83de1bca2c4c19b0b3216220bdc63f02f605ca304c8bb127a20122dac6a30611108e580834b09c5102e2fd805b041d0ede76d89e71db90e2e31f87c2866f2cc44bc87bc86672c9c54f81f6865b39d459685010b6e241437e43138cae23bc22042ff87562caa145c64104e50a0e3d987b510e905260a4804f028909562058408844f2cb42838391135e2caa107cb2d09fa083a10cc2cb0505014e0298b30810b18f404241d582e6069c04682010eda1c5a0e9cb2f084614241be88be83a306fc17f40a195f623ea04ec1bf03be356c6b684f480a7027402984d3036e32fc3c6832d02be08040d381d1123a02820e8c09d00a6134c0db8cbf0f1a057c10081a7065a028404e805309a606dc65f878d02be08040d3812519a60cec06b81e709720cdc308898b1ac6133c2628d5b05161b82050cb2b09be2c9c2b780430bb60edc1ea83710ede05aa029c09d00a6134c0928cd30d46075438f8b2680a71ff404e84d3036e32fc0928cd303ce014c1b28a01145e2cb414780a103a2132c43741d182ca02c406b832d1316134406e890d038a182437640a1964e02842d9405389a606dc65f878d02be0494669809d01ae1ddc3c881e7065a284c4b9896f1656137c029833b165a140c4b980d7123a12e419b86111316358c2658d5b01a201640e981d1043205cc1c583f080a72c9c021805316562cb40db8cbf024a334c19684cb04aa06dc1138cbe84ab356c6b18611098e0eec5958b270086137c06b80d104aa051c4684255964e1dbc0b5405380a620fc1708b2e80a709144c584d10626356c6b1894d0c2219646b684c70776014c0ef809e828f051c428415f904e25c433940a1903217ec596839110390276596809d02be19742da84d3024a334c2838b31036e32fc3bb879101620954505897316561ab417580a1005e2cba12ac981165d057e2da8b271662134c0db8cbf0eee1e440928cd303ce0ccc0928cd3036e32fc3c687770f2235bc0af8b311ade35b444c862f04aa22bc45687e908ea265c28b42558ffa283c5058a310f6228a44b882550c56192a199c6111ac6356c344833314151a264c08b2e8cbb16d426981b7197e2cac593832d039605aa317c2450d9e09022dac4d3024a334c0f384b90c22358c6ad8b2d0a0e0e444d78b2a813b134c0db8cbf0f22027459841d589a606dc65f812519a6079c48e80d503aa16ce6ad84b909e9167e32280be8aa325cc147873a8a771f242af40b7816e163a287c3870b2e162a099c1a306920914423871b054e04cc02245018b6a39d47404479836e11e227cc9750ee913d66b18610881f286c3a7840e898304943a48cd481332cb400f802101311206198833d1675090e1218889164d119659284ff0e5910d60b78508830b21c41e740fb875a0612064c0c9164a250423a8a2f01f510a64428500879336dc6e643b584e602da1d1c43513350e3649b894916790dfe40084f486db13f4356409989fa02621afcd9502821542199c97311ed0c0659786011302283a17dc9811436283a178ca17141d0b9621486ec851b260c475402793760f140138b2a85172cb41c6883c84672474101c81b0a9506f650d84f90fd2008a013c8d5004d06760ce81bc80a318542d988da808b2cb414985f900a21ad2013c3c513760f52011ca0d17ee282a000c001008a243c28e85210a462cc43dd88bb117a1fa41e485fb004601140008b310a42148c3b187bb1176080a011c617004e05f40118809076a167a101c1a702a22cba0f9c18d109d026659683ab138501160008045164a03ac07386168123206c402404596621a9c5938b2b0bb62cac00086a7164e185417d82e50e9a02440c7804504f619644d18b2e804f0264013817282d72c9c0c7816a800300044b98b310ec62cac59683ab0e762cba000c001165d06a61998633154e0d7a0c2c5cb0d1105c61e285cb152502764c6865c808f0f741198b2b07b2011c21b879680130db4287400196620c0417d82f10ec6) (q (ReplayFast.packedGroup 6 0x397c36b451b8a7e1e1a157c51b0fd1088e15782228e4f0e5431c462b9ac618aa327cdab0c9d129659583ab080a129237ec97d0af91bae48b86828daf399c364464f92ba193a368c95d072915de2378576826719e409946c98ab60c72361c489100d1ad659683910a0e26ba355c0011ba90b264a18409059112f600b8794877317ec2f584bc86930d244954179882a0ee2098c163026205e234ec3d90a4b356c6698cbf0d8a154c29242ef9b56050417745918ffe1aac2c8469382821d9a327cdb30c7305044364317862e144a052cb25014a18e2300c4831d8e3b3a1decb2d0bd60ef225ec825151910264b98601097a282a152c05b081104e615082a5027118e642483788c37193c59241b184ee3d240d84249849214ba307c4d312ae054c3bd425791fa095a292cb2519a6149434e453f9d8e14fa2d1cb2b09122cb220ec41d1655165618a85488b272cac0bb8293094911662cc845889ef06dc2d98d48894b137c34944598336161a209c4b91016255a1fec0b1092d0f666ad85a2863b164418ace751cf90a165928055042d08e64b8863881b72cac1ff80da83b32cac1ff837707b1033e56c83a4815309141e7831b078e21a41424023966202a41c8851d0826008c20a86790bd616245958293165e2cb41c8827303b6103427e8845164902a61d68b2a80cf02fc4484063809e0ff2011c0230a3a1a8c03180fb1655018e01184fd015217ac28e88330722186c0ec89ab00ce096c0b984591655008e5988b2f094a25d450d84f70e022c9428380a90bd60e4428e85950472164c33c831d067609140118017079d008e3e887ad019e018c3b887650046177430740cf819e1eb43d1831489ef2a1c3f344a5965e02a42f583910a3a16542c9867909ee2c9428382eb00ce01ac252806d16620c743b887650e761c4c1228315862a126a34ec95d0d0e130a27bcb31165e02a433c851d0d0a0694099898116560eb427b806d14361fcc3a48a0b135a2a2c5418875048a1b2227bcb2f130202a43f982ea88332cb420084f707f508fe11f84191655061615c8415030919d632689228773147445441b7836e184433a882f08f10bb61dc82ec8d330a4c349c03f0c251a26374824112ad19761ca886d0281192e5928cd30d8a154a315c6110d4a0492303c1bf0c0d0db659683ab06d9104e2f5858a8813016443a43bd8722141c1de42d185a2104c1e742d188120b42217c5270d990ef659683bd085e05ca306c47912ad18263a78782800b0ddc00245678ad62ea42b345a99b5605046d988ce824b04943088675105e202a2d1c1231ac619d42d98d491015167e5938d47097223220f7c5a303dd080e27485270b4a1b3410141c38246070a2c8ce990e4d15f674c872a8a933a642a4455f9d2e1caa280c7fb0a01156e3fd8e828aab1bf4280454f9b96251210fc21f1b4114ae10f8da28017087c00540d981b23682293c0d91b4513a606c800a81e303c42ad44d381e2157a261c0f11b3d06de0db8554898306dc2c84125824a155225bc83f0af912d629c865c88af1a8c30d88e68563031415844238d6a2cb220bc8170c110f262118b3082f71dbc0bd438b801a0e2a1ccc75b10a90dee4078931122a244a1a2c0b10f5902860508b30864f0eac34e4321936e2cc2180c4df06010c761a284b4827704ec592431184a623b206fc3af01bd08a64318b30844f262432542259542287c27442219cbe014a0f7c5a503dd08261f5873e840702fc10441ef8b3e08220e0c615148a08ba0cecdab028216a2091c1250b2103363538cd4813b36ac0a083c880a7027406681e701b2067404e80cd03ce036400581231b2a36842d285af0c8a134c09284c119aa014c59888b50da106766d58221028216bc6e68db71b42368c6ca84d3024a335459888ab0dd504ce0d181ce8247173c04e40db86ee10da04ec0cd03ce03640058b2d1baa09a40e082210b4a134c6d081251b2a3354669831b048a035409180db033a074404e8d5b1ac618446b683bb098204ca0cecb2d01b62c9c2d9812511ee334a099c1330086035418d84df028e1282099cb2f1662260432582e302a1036e4b983ab09821b5c5058a1b165d0336596837b1a8e352419080cd0752036c0f78b3081b737541348227038218fc06d8dd504d2002c2d28da11b2a0dec31f81c11a8e0c841128d4901aa048c0e888130ede16cc0d385910a9e115c0188b2e81b7334c09285910b6606fc19c831101b605ea066cd49019a164406c800b026606742d98da30b4a16bc36686451b2a227c6a489191272080a113c0d9043e16446ad8125044e334a112c63f0442036410f85911ab604943ab81d119a508866d5800b028216a20f7c3ab12e62cbc4c085828383002c6d185a4833b04cc5988d49019a164406c800b038204cc0ce8b30838336540a08da10b4a16bc6e68db70f9a36aa0cecb2d1a921bec4844133819a164406c800b1a8e3524596837b1baa09a42d28da11b4636542d98141037e16a40918dab026606fc122832106720c4406d86c30d321a4c59888a5096e067420881c1020a2cba0e0c4170d5e0dc43268229044a1cda099cb31063a16446a485b3114a2cb4099860d0d122cba099cb251a92351c0af884b098618542ec40cd9a92204c22b8b3109822cb4066812519a633546a383210266214c09141339b2a168c37a86a70b5a) (ReplayFast.packedGroup 6 0x77665f864a80932cbc5938d95197e13dc6ce8b2d02be356c6a4847903ba0dcc6ca8cbf09ee3674596815f1ab6352423c81dd165622d43aa89810fe62c9c18c818f07221544009873b12e21b841228679164e0c640c780ed0722256413d876903e60a44149848b07f601240f8802e86e7375432e87d71ada131c36287490e4e154466983ef0e761bac4b882a98bba1b820fcc24f0c7a185c33941f186e205ea0eecb271b5605046d9855910da255c07c8dd50d5635b42638cd30eaa0c64122834509a22cbc1e781dd03be15440ec415f96622cbc65f84c11b2a036427b864506e60aa43e68dd5017e07bc59681f11d62057a0f8cef11e860d4c1968e75110e1aa47af8f331cbe241c39a415f855239d465f84c11b2a036427b864506e61f346ea80bf0a7e260450d8353165a07bc19688870d52204c25c8ec71ebe2cac72f89070756399c2ff8ebb1d9e183c34e811d1db63b744f581f90e9225040f883cb085a1b9c3be815f134212ca0fccdd51b2a356c65f8b2519aa26144aa873708da351c1f741f183f2102c3a841b183e206c2154cb2d197e13046ca80d909ee19142748d9d0b5209b41968e75110e1aa428c8b2d06e6365465f84f71b3a130406c86450b5213a413682a9048a375473a8eb10a7e2cbc4c087f3065a221c3548f5f1ab60a3c7a18ec70b0219e41a98dab1cea3ccc65f8b2b1cbe241c2448e670bfe3aec1338ecf0d3a133434445199de23d0c1a98e75110e3d7c7998e5f120e1cd2266c65711de0e8432542a99cea3ac429f8b2f06a60cb444386a91ebe3ccc7a184cd000226043f987550aa224741c88ec71ebe0aa407a8233082e146445e8e5f120e1fa473385ff1d76189c76782010d3a1e141398954899b3bc472f89070e690dce5968cbf0982365406c84f706e637540f78645017e0cb473a88870d5239d459789810fe60d4c1c888871ebe3ccc5958e5f120e3d0c2668b270632063c00944cd9de21cd21b9ccbf0982365406c84e909ee19146ce8b2d1ab6352423c84cd0eaa22d473a8b2b1cbe12242d785b702822cac1c88b270632063c6ca8b2f1d6226042a883750fe60dcc00988cf0e760e544b88d6d098e1b84375c245164e2cac2ed89590dfe0f3c0ee81d88dc3260432c876d09b6080447284c2899b2cb46ca8cbf09ee367426080d90c8a13a42d4826d065a1e341b9c391164e0c640c78b2b120e0dcc77884fd00250dce7638f5f0dd50aa627e867907220cfc49e8b2501621c1c15484cd0342066c14286e106e51bae1a98f431e663ac43ba46898dd61ddc4478903057b365432b88ef057a1a22354c8cb0b2a1224354478d86ea3ac2343c22711fd0f0e12283c285cb2c9c2ed878c81eb2c942838391048a19e4383833b016210f414282e480272c9c3f680ed02f6004c13540f381e603d426940f992ae1a1c07c43c386320f0a3f7cb2519a61b1429d47e7919e05023ebccd50cba1c9c6758ce902a61f5c3bd47d989061e3c212460d964e351c25c860c8c3b1d5430e42dd9b2a18d42788edb1dba195c76789f10ef63aec17782dc8fa31fb40b947c98cf6111a226c2450cf2097449a844c8f773aec3b3478d849a093c3f686a102e5147e767878c845f29143e14135848a286c4c0818f063208bc0c2889512b2079432c81d30f761acc28f81348bd317d42d2867d0bd2120c2e2878f0f9117a6763857d0be6175420d8f370bd11f262ea84248f47169433e876b10ae0d9a34ecf330f450976592833b01de0972307cf431e6617d42d287771d8e120c3d144d38fda05ea07cccbf01f2255a132c6c504c911760a08dab1b2a32fc17786e901f318ec269860f01f211722f4c69d04ef09dc2f447278c721c9c34380f08f872a7c4098a9283c70c640f147a38b8a099c44787a289ef130427b47bb9662263458084da8f532cc458087a88d9b14ac36647a992f2136a3d1cf431e660d4c37547758a7e1dd23d0cb2d02651e5e522899a84c33d7c13047918f222cc23cac75309f11e464c682288e6b399c2be85ff0e691e3644782670dd51d6e16f81b2841b1d6c106436791423d5c23485c50f1e175479b82771e8a0d9a0a4c507016205223c3cf5f08d11e0e50c89290f510bb62ed82ec8ecf17143d282670ecd17a623885e88eff17143d287348eef16042f9826710d61baa352cecf0b461f120e1c1250d4a070a130c5ed04c11dd675d876b8b023b3c2ea84f10ecf177c33e876388e222842f4c1b31eae17a239ac5d50cfa1bae2ef88a104c311c47ab82610bd311a416f42719dca09c213bc2770bd11a7613b8f4a8b931cd42f445a59daa3baa2c0ced30b9113c67698eea89d313a42d244719f1211c216fcf890b0101de2cc856700ee163211cc75304710ac606582b085a31d3c16f425584aa0b421c5c0e70715032606280c70191038606580e109e103ee28e80fa8133026459646098d3a2c92292c5251649130e4c1860881e306dc07840df801a037a0dbc1b7098518462fc86ea8387070c308473186ea17120cec731165d002e005819c8eaf0e4413545ff9d8e17fa3a3c36509fa045a2ffc5ff062a3b4a2becec70b923b4c75886d6862b0c542be473388920edc399473799d61f64674473390461daa1d8c3b10086176c1b8890081330e1404c4731887e1812396c43f0a590b7673482dc857b370415e8dbe8e57008400f841c8a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec055841507160afc1378294819f0e4c28a40499cbe32fc2608d95074e036427b86450b5e375405f8555072a0d4c7af8b2d165612246ce8f331de239d444888cb165e120c0248f4306ce0cac6d581411b6621b4483855f0ece3aec7584049965e120c5968b2b0912397c65f84c11b2a0e9c06c84f70c8a16bc6ea80bf0aaa0e5473a889111963bc41a98f5f19aa36746ad8f331e8601240678f43165e120c5968b2b0912397c65f84c11b2a0e9c06c84f70c8a16bc6ea80bf0aaa0e5473a88911196263477883531ebe33545928d9d1ab63ccc25c83c31a8e063c75882450ffe1d9c75d89070cba154c0a0815302b221b420a8db31b5614b432c82950a790f0e40984b9090626347af8d95197e202c32e89070abe1d9c75e811d05de107c580852d19d633a42238ad90fb61f742ee8445151a2aa43194049964e35244058eb10fae1ffc024436794a208043a98150852b0f0c2b140cf9e862cbc2418b2d1656122472f8cbf098236541d380d909ee19142d78dd5017e15541ca8e751122232c77883531ebe33546ce8d5b1e66176c1e28b271a8e111425c8813101619740b88907154e2aa42af80cf023a3af43d2867d06ce17d475840cf9016365465f82ef083e0a546758ce915be033a1e1c377079d0e9e06c84e8872f2cac2e583ad06ee0ffc1ee4395965a008a07cc0f90dd100b6592802d08750dce2fd88110da90c3e6ca8cbf09ee36746d58db30982036432285a9061e14fc448855901ca397218ec58717861612187c5a30ffd0b362fd85310862185a12ec829104a0b02035cb25067619e423280b104ba085c1098497054a01ac20a853084cb2c0413242a3964a013c0168396852312e41ca865d0ab237544ab87cd1b5506f648e87550a1a22c40de405d8522031c02e4275965e06b43c582c70599095e4c08a87084e1af410040298052008c596423783ae261433d8b85046e1e2c12b41399d8e3aec2ff851e8193140c1c889a8805300a4598405d86560482024c9070f7500f619f82a4805300f402480c9165e050465f84c11b2a036427b86451ab62cb4024803d0052351c23c8d9d164e12e41ca88cf0f9a37540f7886d0a02397c733855b0b2a2cac19d898d0656241c18a82750c2a294410081210fd21d4c35e85070e7a03bc4c2805b0c46017409c82a30ae9032659280c9165e0a46580832b024222dc3434275807a0124593832b0f9a375425c8d4706a626345808f5f1b2a356c65f852d088e091c56c88b70bba048440c8cd5154e2aa4060846d023a3af43078eb080532cac0c7833b131a091458085db165e0cac0148a51040207043f486bd130a0fbc1e788b503ea2562014c029088e0fbc31488b70e960542132c7c10df200a201ec03d165d09266ad860c83d332fc3f740f99ab632fc5938d4908f203e201eca1b1b2a32fc27b8d9d1b5636cc0a0803d10da37543aa804912f22cb435585591ab62cac07284b903e2255c5928cd508f214ec6a3815302b2063c18c85db09a207840f489a703b20ddc1ff81eb88120e9a072cdab1b2a356c65f8b271a92063c2ed847912ae03e426383bb19a600740bb877b082a0ddc072856282b732fc5928cd304c900f65978b2d1b2a32fc27b8d9d0982036432285a909d209b42808e5f1cce156c354815b007a01242418249165a2cac2448e5f1baa12e46ca8d5b03d60bbc237897d062a047475e8eb106a63d7c30742499de23ac46ca84f71b3a130406c86450b52397c733855b120e0c541a98f5f1e663aec7a1877e83d732fc23c81dd07de351a0adcb2f009225e42418d95165a32fc27b8d9d0982036432285a909d209b4280803d03d6356c6a3835309723d7c7998e5f1cce156c3548a1b03e23d0c4838b25062a1f8c0ad8ef10ece3aec758415b9d622c945958985003a0eac66a824506a636ac75d860f023a0d7c6758ce902ba056c33c815f0cca26d42eb849883d72cbc01e8d95197e13dc6ce84c101b219142d484e904da14040248f5f165a120c3aa8a1b1cea221c35481f1164a0a64000831909a207ac7a183531e662cac72f89071cce0c547588ebb0ece3bc41d5815e83e3105c35388bd0241057e1228679164a09741a28935109a211c211857f030900f65978049164e00f46ea83531ab632fc6a484791b2a13dc6ce84c101b219142d484e904da14047af8e5f1cce3ac42ad831d06ea057c380890707de3aec669845d023a183a0afce5f1cce156c18e8dd51e662c9466a83ef08ba3bc4483811d1d7617a201eccbf1b2a13dc6ce84c101b219142d484e904da1404024803d1659007619d8245003a007c4238b8504ad00f65978f431cea221c3548e750eaa15444c687f30906286c7af8eb10b223ac4593831900020d4c0c78f331656241c2ed80ed1d761d9c77884d3087a092401e86550c5e079439c81d30a2619645e1827481cf176c595404996622cbc024815f03e2356c6ca8cbf09ee367425c87cd1baa19740ee84791a8e2cb459583ef07c2176c18c818f048a0cec1878629038a1d2c073889d0e76185c1b889710bba1b842b241f18972365465f84f71b3a36ac0a08db30ab221b44ab8dd50d56356c65f84791a8e0c643aa8551048a247433c8b2d13021fcc4098b2b0bb607c465f84791a8e03d43f686c50aa6334c437843d078507c639d897112de0d4447c83e9164a07a442381d90741) (ReplayFast.packedGroup 6 0x197473389070afa17fc13385df08e206cc16f84691eae2284446811d083e334c437406b9b5616a40a0824510de19e44488cd303ba21944658291015e399c483857d0bfe099c2ef847103660b7c2348f571142223408e82ef06be37546a382f30bb60104269844f0076027a00ec4b91e860d4c0158029097e2cbc3518f5f165a2cac1d58e5f197e13046ca83a701b213dc32285af091239d42db80011b3a356c799805d03e2120c6d585a91baa05041228db3112221b446589070abe171406185db00823ac475d87a504ce177c23881b305be11a47ab88a1111e17d408e867905de07741a2833b03fe007403540c39656122472f84c11b2a0e9c06c84f70c8a16bc73a85b71b3a16a444888cb1b5636cc0a0886d120e157c2e283531e660924374811d1d7a1e9413385df08e206cc16f84691eae228444785f51d6101ae0c2857f136900b64468762805700a40008749165e1cec4c08b2b00562c9c0c785db063225c44b7802d1baa0bcc17e830301820d4437186590eda12cc0e0844e805b2cac0008b2f0e0200ac72f8cbf098236541d380d909ee19142d78b2d091239d42db8d9d1de21d2439d89731ab6352423c802d12e23ac41ba83531ebe3b1c79980bf11221ffc7a1876b1d76241c32e86391ada131c6d986eb055236aa024c2bd023900b659680228057000459787011d8e286c4c088450e923bc472f8cbf098236541d380d909ee19142d78b2d1656122473a85b71b3a356c79984b90a6a00ac6ea80bf11220d4c465881300463d7c7a18eb10ffe16043b585d51d76177c48384710cba06cc0ee82df0f661ed43d38469081e1df47ab815106ce228433e86351db63b744f589a1038e13640aa887e80571d2420b86a7117a0542000cb2d16560124014802b00022c9c0c78b25005a141c1738391002501260158755104a00a45958001164e176c0c78b25165a00b428382f305ce0bf418186e303fa21ec597898114361cec4b8896f06a20e4406086590eda136c33c861506ce29f40e0870d08aa02c422781d30f36237408d848c80570004593818f165a2cac592802d0a0e0c640158391002500ae5968b2b091239d472f8cbf0982365406c84f70c8a375405f88911b3a00045938cd51ab6352440587d7120e157c1d385af0b6e232c1ca802d1d8e3d7c7998ef1165e0d4c7588ebb1d9e3d0c3d14001965a00ac024802d000203d43e6804880572cb459580490f9a00a41ca8813164a1d5419d80b10a0e0bf4000802b042e016c597898114361cec17d855112e225bc1a8861d02560d9c3e4884d07a2069435686190bf60a1c29c4049964a00b40148049165a0e4428384cb0e0d01261a98ef1165a2cac2448e5f197e13046ca83a701b213dc32285af1cea16dc6ea80bf1122232c1ca84b9005a3b1c7af8cd5164a36746ad8f33165e3d0c75887ff0b021dac2ea8ebb0bbe241c238865d0366154c16f81590e6e11a44aa880c805b01240168b2f12f201ac5968b250a062cac1d58b270bb600a406086590fc2057a035cb2b005a2cbc4bc80490052160c3aa897112de0d4403580c1964e176c17e83030dfd01ae14b89790eda07d41b389c708a900b65928b2b165a00a41ca8049165e00b44c2897904ca007420a86950d360bf41738483097224747af8cbf0eaa286c03586151d620304454818510e20df424d824b03ca03a413a406b872a2cb40148b2b00922cbc016897904ca2c944c2801d082a0bf417382f30a060eac41280c300d6057a061c2370a1e16c443840c19656122472f84c11b2a0e9c06c84f70c8a16bc73a85b71b3a16a444888cb0ffe17147a18dab1b66050466a8b251ab6176c2e98d47049215644838153023a0d7c332836e80d716c42a081f3084500b64bc8b250b061d5450d81bd12e625c44b782f1052e0a641a88a2d06760dec18282fd005a01ac30a8201081e115405a82bf0ee2061415a82bb0d6e0574061849880d725e426c84e315be2b640d44049818218540148049164a03bc596850316560eac4c2806b165a32fc024839501823d7c5978483026a01240608b2f10260cac10087530dca073402d80ce826b2cac2448e5f098236541d380d909ee19142d78dd5017e155473a889111962c944c28f4301de36746d5801d028236cc20a886d120e157c2e28153023a1ba4124818f0bb60b040e0816880d72c9c2ed83e1165e132c0af813504ba060c46b88d900d505a60f088c282a70d4c7998ebd0f4a099c2ef847103660b7c2348f571142223c2fa8eb0819f2c94077833b0c3503065928b2b009226141ca8029165a140c1d5898d165e1a5434d84bf09960da40678049165a2cac5928503075603045968b2b072a012459283ab131a204c4c283c50b6211142ec896f079200741228679136903060af8b2d1656122472f8cbf098236541d380d909ee19142d78dd5017e155473a889111960e540148049164a0eac4c68b2f0906204c75887ff0b8a12e434a869b06a63d7c66a8d9d1ab63ccc580852d088e091c7a1865915b2094c2ee8445151a1e140b48aa90182154c32e89071d761e9413385df08e206cc16f84691eae228444785f5023a0e4420f81db1a8e0b2c29e40cf964e063c2ed83e1048a054c5958b270bb62c04195852d088e19642ee88b70dfe14f441482cb151a0f7419183d70bf60df402d8239019e0fea0a9c01d0676)) (q (ReplayFast.packedGroup 6 0x1f4a031c391130e0a4c0318176819f07144ca876e81772c945978b31044e001c00088a5037a00c405d8615149e08040dc86f1165a13f459583ab0bb60004573898110e608e4323818b005e0f5425d89d081770734597402b8bb60b94350802a80632cbc0038031000101263728624805716740094007837a3d7c5978f4316622cac65f84c1148a001c7788981106204145968e751cbe36ac1298489019237540158b2b037a2cc45978007165a1224082825315c6260435d867b106236ac72f87f31cea3bc45228f5f1d8e3d0c65f84c11baa033c35a80b1068a24d46ad84f705d63ac403686cd04060a4c05f85b711220dd43ff85810082352423c80bb1b2a05046ce8db310da241c16e8048819f375459581bd16622cbc0038b2d091220c46d58e5f13021fcc73a8a1b1de229147af8f43197e13045928cd30d8a1d2428b80f30aa20c9421782031b2a02fc2db814101ea22446d988cb10da399c2be89070bfe057c28d811d0dd214ec06780f1008900ae5938d470b3e12e4409899b008210bc1018325080a0ffc1ad80bf0b6e3654075844f112236741248d5b0676232c6d985590056056c733818281931d5445e848481772cc44c08a4505c625dc33081d102a101064098a9f133614e40d44007965a02ec00380b10676218402081bd164e2a7c4098b31148a032402a84b4817720c45974041800e2cbc5958b2d07220f84418803b89fe02c419d88611351001e59881bd164a001c412893d00762c9c1ae8805082e22f43f4403b800e2cc40de8b2f148a2cac59689810c0a22ec45e824509fa0e4433c87e906ba11141e2865e800f32fc2608cd3164a1b140798527166206f45228f5f165e3b1c7a18b2b1baa02ec34a869b000e36540f78645017e01046ea8cbf0982334c59286c501e6149c0038d950c8a02fc0f78d9d017606f47638b2b023636ac0a086071b6621b459681e90a021ba47588e6906ea1b242c086950d363ac425183910cf20c647af8f4310ca397c08e80af06a61fb42ed818f09a605e43b7803b046a081a020cb271a8e010425c8813153e1f0c27d82630a02127c29c8aa715520db45968e75072213f4443841904e60fec35482d308060b2c1c785c3106236ac17782451cd2128c09a844f0bfe356c198822d08a63af44468eb102b9046e4188b2e80933aec024815e800f2cb459881bd148a2cbc571811b165e06f459280bb0d2a1a6c1c884fd16560eac38c8b31148a260450d8749099612fc19283f90c62124c509844507b628c454c8a9d0806001a08dcb2710262a7c3e18981124e1fe427d8aa7155213744bb82e30f6e0ccc301888314ba05b4331886681e7070c27b40bb965a07846ea8b250d8a334c0de8b2f1d8e2cc45958cbf0982122473a80bb1656091418c80f281772c9c6a3859f0972098c0db842f040606c405f85b7110e1aa40e98d9505de39a425183150b02375465f826309720bbc1228141153e204c73a84fd16560eac1c884890cf236ac59286c519a629147af8f430e922a4c72f811d133614e42058a0104e60db405d8eb101d623c46ad811a83a72c9c40984eb0dca2cc44c08a45064a25dc1d140f381e61fb42ce830b0392074a0f0c831165d0126767851b00921e3a0e9c39109fa09aa0e8c9630af107365988981106214b45738000837b008c59641b19b5636cc327886d0362131c32482c48363365459286c519a632fc39341a992e60392018c9270e321d2447986e50061065e48d854a803b00745924175966205d427141858c2e14c20c1c57d0bfe146c0afc35302bd05e675e8ec70dae18d4446815d8be617d4144827102b905d65fe84da82d31f1c203842882bf19f4144815d869a09da0acc6a303c505563ce865080632cc4452828d0061054e327865a829f0e442fc8586826b0ce4294412b8c4e05d208dcebb1d9e169444782890be609c40d840f5964a1b146698cbf1b3a070c30440f1867209140cb40eb8672113a072cb2d07221fcc1fd4019802e00640224001965a00040994057965a17e402b83c1041d033e33c82450672068c15c897e8187172c0bc40c193662cb2035cadf044901762ee87be808336546a380f110da0502015c54f120d00a618c81d080030004598401d81d60a12009c4fd0fda1d5a000c02b00522cb459584c5003a2c9c0c783190026397c65f84c11b2a0e9c06c84f70c8a16bc5968b2b091239d42db801d164e3ac41ba802b0052132c1b485db0d4218f47a18353165e286c3518f5f16e600046ce8f3300ba120c0728dab028205ec6d9830f0ab217144838ebb0f4a099c2ef847103660b7c2348f571142223c2fa811d0a5e02bc37481e50af6375446086590181004e1c88012803b3d0c1a9802b0052132c25f86a31ebe2cb459583ab1cbe32fc2608d95074e036427b86450b5e122473a85b700021b146ce8d5b1e6612e400e8ec7072201ac596801d072200ac01486a31e860d4c5978981099612fc2628f5f16e61a5434d8b2b075600043628f33197e089c2d68dd50186063c2ed83190082033c113898114a2047c3f48626819f14b4067865904a60bd40fc86210076053c03083d7013e081c1f58415006a161a067c8130a5a196429e82cb06460fec02d85fb0f0a11443f440c39656122472f84c11b2a0e9c06c84f70c8a16bc73a85b7017e22444658ec7097236746ad8d4708f2) (q (ReplayFast.packedGroup 6 0x273c1b18443092100ee5988007005201240008b2f15c625e43f08b2b093e181412988bb117a26145968ae312f229143408b2b0fd20ee401d404980522cc40038b2f12f20b8c19b87d50df22cbc573871912f2286c46080cf137224ca020c6d901f500a65968b2b000e2cbc0248701164a2cc44bc806b0142000457185ab148a0914340833b0e3612f41498059165612240508b2f000e2cc44bc80010b5632fc2608d9501b202741d38dd5017e09b4024832d1cea01ac3808b2515c609145228681067612f438d82931cbe224446581411b563d7c66a8ef1090600a427b8eb11b3a1ffc6d985c510da241c75d87a50cfa0a243ec85f5023a010407c405980822c9a014c33b0bf201640d18029069206fc0938223070e26ba050c0071662012459789790e322b9c050875f084e0d9c11489b911810286598897905c62b9c4b789710fd215e441f82d1052e271c26d406b800e2cc40248b2f0e022c944bc8b2b075a095c07b81cd067609140358b3104ae07342f58b2b075a001c3808b2512f22b9c38986810e76141c3a582a3014a030428e877280d7000457186810e3612f4283844080932cb459583ab165e2cc4024800115c6001c4bc85ab148a0914340806b01de1c6c19d84bd052602ac59383ef05820f840e281d71436132c25f83db06d61acc1c5817280d701245978001000e2cc44bc8ae3164a01ac05040ab87562a7c4098841130a0302050c759164e204c50d85a7038e0ccc3fb87f107320482035cdd5009232fc2608d9501b22cbc0008007166225e42d5809d017e0e9c13681411b56334c59286c501e636746d9886d0a022b8c1228b2b0912120c3038d5b03d21ba4734855b0b2a01ac7af80a11a923ac43ac86c90b8a397c2bb8ebb0f4a286c2d38e75023a182c23185f504e2223c144842481432cac0248007165e2cc40008979048a01ac59282d515f22bf452284fb153e204c5498aa70cce273c1b0406b87561a8c2e881590a661a2a031cb3115ce22943d44049965a2cbc0038b3112f22b9c38c8049115e033c26d4049800e2cbc0318b3101422c9c4bc806b0676140c0778b2b07562b9c38c8873118227644c28023009212ec33c83fc80d72cbc0038b3112f20b8c1ac81208093286c0038b3112f20b8c3f4806b149e0124100406b966201ac50d8927000e19ac573871912f22cac1148681088a1e141228afd15f20f1454d80a507ba1ee4211879308b20e9405540498af20122055c3e5027902865978007166225e41718b2506b20482031c063165901963ae851080c72cac05083e100c6069c269406381762cc41008b2b000e02840318b2f0cd618541f083ab0bb625e41718ae70e3221cc3f487951182062c4dc88c504a61d1425f84cb06d205ec1ee80ab0f3e019414940cf915e0b444de88c080cb01943d640bb965e001c33580a1067603bc598897915ce139c34082530e8a02ec598897912ee0b8c09040bb814a2cac1f083ab0bb621cc25f84cb06d205ec1ee80ab055a0a4a050cb2f000e2cc44bc82e3164a0d64090406380c62c9c4938b2f14362cc4573800712f2204c277845b112d018e5978a1b000e2cc44bc8719148a018c59685cd088a256a031cb31148a0c9201dc847136900c65288a4f06b21fa41ac812a80571bbc0b4400796622cbc00380010e322b9c01588251156246c3a680311662001c000802b0e9a2c945968391005a2cc445588251272065a018c9811436152c33b87550f320d5c49f8a4f02ce11fc1ce821c805b0cec00e803a80572cc4597800700022b9c38c8b2b00c62cb427e8b2b07560e4401680ef01422cac0168985165a13f40158b2d164e2cc40038001114a0e445978ae70062260459840318a5a0b8c3238a4f0061028601d867901620cec02a82eb0646051428282451269018e4c08a1b165a1fcc05d86b500c62cc44c087f307220b8c50d8ae70e32229429688c50142191c527836715fe15e421382d1070202c453e8a75150a2374470848d0d3e044c43e81630a12279c416406381620bac28484ab0962018a05dcb2f16622604596800700020b8c50d8ae70e322c9442287490a2e05441928a7d0266083454287ab0f5e044c0ab813080c702c419d88610cf22cb412283a1089e25cc1d4804f0a2e0552018c92715ce1c6450d857901d202c4246823b0a1100b673a8b2d1baa00ac59384b9197e167c6a3800706a63ccc0de8f5f1d8e3d0c2608b2519a6098c362803112ba06c472f89071b5610bc10185a90a02399c44383150bfe04cc2ca85811ab6099c23585df023a00b2015cb31000e0004015874d164a2cbc0c780631656176c19d89810faa0704226402b80c62cac596839100560f8401d402b96562cb42448e7500c632fc2608dd5000e04cc27b82030b6e356c36680bf01760d4c0008f33037a3d7c5978f43164a14940ee81b1110e1aa40158e75110e2cac59683ab0bb61c6459889271cbe241c733857d143621cc3a48343128603a43dc8955097e3ac409c40bb966226045974063800e00042e78b31037a2cbc00380bb019e03ac0008ae7114a191c296861516562cb41d584ff0bb600045738719143621cc0c5802f06da018c28440eb9662260459740cf8176001c59780cf1662260459740cf96561fb459683e107222cc40008ae7114a191c067852d149e0b8c1d585db1146286c4398579097e) (ReplayFast.packedGroup 6 0x224432d85910f8a1cc43d28267021a223c7678ec700830d64090403b80462cb2018cb270fea220440981f6802b00c45968b270006038c59584df0756239c5978439087a0104598898115ce14b45278615114a136c32382e30cd6000c27e87a11026237c4718773002a02ac3218b25054a04ea00ac391000613f4409801501a600ec3f488b302fa17ec2fe8212802b2c9400a813b106617ec15240318cf21e845938d4703ce16cc6ad86cd165a0e44409800301c62cac72f84df09120eac0298b31165e3ac403580311d8e044c01686fb1baa02fc2aa8131153639d444887ff018204741db84490796001c1c6814b08b104c672f8b2b00a61e845938d4703ce16cc6ad86cd165a000c0718b31006200b437d8dd5017e155440981131d8e3ac41d584df0cf20e4409880071cea252c08e414b8bf60572016c391005a2c9208ecb2710262cac597813f1e662cc457383ab11ce10fc75884891cbe19e46a381e70b66356c366839109fa1bec6ea80bf11221ffc31a8267021a223c76787c50cb604f466980b1124e21cc50d8719023a0f34284413f9662291419287968227000c0718b2d16560eac26f88e7087a10e40204031965a2cac5978679027e044c5938b2d0cf22cac5988031027d044e1928112827f000c07183ab09be239c2438b31087a10e421f8b2f164a14dc00e833b0f7a084c31f815a82631dcc22c86151399044e5178112822f1dcc59583ab094a054c2c985fb0566036a089c74909f104367a18f3306a6228413040f781ee2cc2075c2df06a603aa07bc8ab0c3e12743ea4047877e115a001c0f71656176c0018b31165e26042b88043165a011c598874d0005041e1bb8389032503de5988003164e1bec592833b01aa2cac596871f0ffa2cbc17187d50f7a15c433c8a4f0ee603dc1c88507016204fc24686f710b6054c0bb814b0bee0fb41fb84a90fc903de39789c9022e273c15740ab94e2294452788131282034c01d84750de220ec43c403b81a612da003c6570d3223c2001cb2b000e2cb4001803b0c2a176c0218047964a141c06a86f7067602c442d871f0cf21dcc0a982c307da076201dcb31165605b40038b25165a000c597898115ce010c28380d50a5a136411482530cf602c442d82eb126a0b0c2828377021a231a001cb27165e01ac598898115ce00ec6ea87a11ab6001c66a8d4710160f6409884b9015602fc5958b2d091205b476382211de20e440238615148a3ccc75880f7114a23143238aff1cea0cb472f800281ef1e845958b311baa05b40038cd5165a00ec5978eb11de208841ec8489164e356c6a3880b026212e405580bf008e2914799813d0a0239d472f81068007204c44887ff018217540c5867d0c6a000c39985310e0a21f446f40658baa18d40ac404793022b9c4098d5b064a266c2968e75065a397c79981071d6100ee5968022800f05b45988dd51656088477887a11ab62cb42448183165e2b9c4c082e31cbe00ec02185db1d62044c30a8a451e660e4473a85b7000e2cac5968b3104422cbc4c082e30226293c0b683910cde1e846ea81830076176c0218ae7034625cc3f486790e1e083403280b50fd621cc493804701ee234a0d1cb31165e05e408940079a9205e44b987e901b619e438780d300ca16240038cd3032f0f6440581079d8e1b3405f88910ffe030408385d502b319f40c540078722141c003414390fe06941b9411396622cbc4c083251436145a083cec70c6a13c432b88ef1d9e09040894027804e151c2ab85610a62041c41485a08077260472f84891d8e3bc46ad8b271a8e12e40f384f51d62050c30a8a451e863ccc1c88e750b6e05644058cd306ce00ec3f5414393020b8c192814282b30d4c6ad852b09722b9c05580bf11221ffc06085d501f219f431a84f11d9e1f1432d864f114a191c0ac418b9e860d4c07c418396622cbc4c087131436145a0b6cb31131a2cbc171816d149e0d9c2bc88af08aa0bec4e388c482f30d9c50d839e82db2cc4597898d0f220c940b4c9c90ebd04fe058813e82cf0df409b4163964e351c209415f8086176c06d837703d50576442834082871d243138142829303540a4415b860e01c415341498676052209ecdab027a18e20acc8131db63b7400189f113d614c438281c7073500f601e8b2482af3ac436b865b1d621a942784155901604aa0a9c7730d0500ee3d8803a828b117c405403d811e00f438540038b360dfc001413d87b2356c5938d470972202c24a41398f4a18042d2413581622cb428381350d5a0f4209acb2d009e23d2098c0ef0a5504ae3688638824f39d47638e5f028236ac43682511d8e1e3c20d82bd12a1046e31a811a803b0cec00e40478f8e00ac023411d902600ac21983c507b9046e2ea867d01f1044e0a987c4817702ec42b80ce81f322842e480e901d61d6a07bc943047503d659685e708060fea079c749044e0542078c6d10fcd00ae373802a81df0f64091862a81d73d5c3c340e99ebe11c2067c5490b0103061ba8580817715242e240ab92ba11da052c39707e9028612c859c80d72a843c1404987622caa01dc8af05a100a6027878507e5001e4c38440800301240008b31000e26340148605165d00a60148b3100760324597405996622b5c57c84dc80772cc40038049000200ec597897905aa00a430288bb117a2b8c59789c9137e)))) (q (q (ReplayFast.packedGroup 6 0x8400080d709fa2cac0018985165e2b8c3f68173030e1b7c385805f014e024c246808b065e09e2037c0790002035c5968b0109fa00741c8867b07e2076c139858f0b0a02cc1da8b2f00e205dc109812d00de01cc24680b90e59039e580807900022cb427e801d07222fbc33d872d0cd2018407385b116560fdc12540e7904e20844c840b98cb22b9c13e40798cf62c045968391004201e42f58421077e10c43ef40798cf62c045968391004202e403d807881732cbc33d8b01165a0e4401084fd003a00045f782e113021db40c680e7031a16645968001099212ec26580b901e2035c59684fd07220154218802d063e179c2fb8a8d0b622cac4fc8563036a00cc165831b06fa0f1c13c82e903ca0c5c08c40f18426185c25340e780fa148c30b864100aa10c418f85f716560c9c01980d58d2a0bd416583c680fb01f442c80e70d1e16c205ccb2d07220b3203dcb2d05fe00041c884310bf608bc0b28b2680f3166459680010cf6185c2c68531032a08bc0b98049164d00b640988290cda2c9a010c43d0555007600e8021165a185433d85990b1a01ec03c839100fa17dc2f380010006063418d8a4f14a22ac455f857901722944527801d0af2008459686150cf629142cc858d00f601e41c8807d0bee000418d810d0222043c59786530c9a03cc39d8b2512e62cac309802d0d7102e613c86530c9a2cbc07981510fe6286c5928b2b005a1c0c41c81af0e1a10d200ec021165a185433d80f1148a16642c6819516020e4403e85fb031a2ac455f8bef09fa03540f28b2f003a19c42468213016a05f410082b101720f8c1be802f0ad2204c1e28a07152102e6596867b16020e4430a80210b3216340ca80d5003a19c427e848d042602d45f7817d040227ec158401d965a008430a867b148a16642c6819500020354046864109fa0e4403d807900fa17dc2f3831b15622afc00e802d021a194c05c816f064621dc02a837d0426040a00ecb2d0722185433d8021122e079403e85fb0b320b5c5278abf17de2c944a0801d0d220802086c78b165503560008b2d0722185433d8021000616642c6819500f601e403e85f70bce063418d8ab1157e126c13c824f01aa008459686150cf616642c68b2f160213f41c8819517de19c42468213016a05f4261820081ab2cbc59686410ca613f41c880d506362cb40be84b3164a00b402a80b9063d0356109817306d22caa010c00100060c6c0108ab1157e2c0459683910cf6044c59780d502ee024c08684fd134a10e402f849b0c7a05f4259410d965e044c52880f280bf017c21540d5965e044c52880f3002e035400080210b262cb206ac973165e2cb40bc83ab1655025e59280d50a0e000c18d809300c2023c05380970219044e0008b2d00422c94161850701aa216a086c055091a18f4036849a80e32cb45928507040a1c2c0bb402580e2009410940f1950e2cac59780f1165a0eb430a867b0d0a069421085eb072200043a3821107f6016c10d829314fe2a2443a833f128212bc59240f194a2293c2bc4021957e18545808b2d0cf6006c010801f01e22cac08685eb0d05043630a8a450b2e2cbc4388531020e0f1414040f192e6043430a8b2d0722000433d8b2b07fe044c27e836d09be0c8c2fd805b150a165c1bb87ed0d9616343828875067e24e44a08781164a1ca407880710959044e3958e750002397c59580530b6e000c596816112e6043458088ef157e18541c88ec70cf63bc408985fb0bd6291452887e9150a3ccc2cb80db0e0a3ac42ed803b112202ac66a8cd30cde05341418789141d044e596801f0042006c30a867b0d05043630a867b076504264c08b2e81d7224401d40e9869a17b407480eb036503de4d28199029d00f679988911d8e00f2078c0e3049e023421e80ac807313fc3f684df01c6000c18d8147014e00e4376863d0e39034e001863d03a9033e4678140816f18f435f40ab9b2a048c06c83d90c8a356c5938d470972202c078403d8cb61bf406785d5007a062a044c939010725bc3bc87e880d7020c044406593a2011418f85fb139a016c41b885e80c7356c0b1403d8cfa00f2020c94b023500f67638156805b0cd4388401d818a1a5a00ac6790b1202da005cd5b001609a42db81968007000c00a8b2b165a0eac5988b2f1302176c4398230802b2cbc01e8b2d00062cc401688a5118a2c9c25284fd0722204c33c88e311be007401e8679002a2c9c5978003166200b44528b2d10261a8c265898101a60b844d282e30fd2185408b401d964a1c7c09d8709003a1054152843d030900b65958003007a19e4596802d09fa0e441d58b2710262cbc00a8b310d46132c4c08865134a0b8c05a820d0fd2045c30a878508b2274201ecb2f00062cac26f80e300c62cb41d586790fda00f459284650e3e007419d80b10c7e218449a81730526096c0848612807b2cbc598897905c6010201dc94b0ffe019200acb31165a00540018b2b07562cbc4c085db10e608c2018c2a1053a0dca00acb3116561e8400a803b100206b459388130006038c4528b2d075600c41e280db0b2613f459782e114e202ac01e403b96622cbc3d08b271a8e079c2d98d5b0d9a00540d6881300062cac72f84df044200ec596848907563ac44c0813f05c63ccc0038031078a036c2c9871f01ee375405f85550f960cec6698e75027a) (q (ReplayFast.packedGroup 6 0xe44002801700361014016801904e60c7c22085fb00b62c94412845101e5001600e8bef165e268c32c8321005200040028093011a10540b98617030e159a002c00717de00745978b2d134619644c0802916020004001831b00420e4433d827f006a069c002804b00662cb41c8806d08e60a4c0bb80450d5a0c7c2fd83b900b60222019c7f3091900160038bef003a2cbc1908b2d1346196400080030e2e2c9c40d831b005200d413f8b0101fa00841c8867b091e02b40428293082a05dc592800506ee24ec10a847b01860192016c03f080a0d942838b250c261d84180402980220034003800116561f3401640078002000c6ca8021001e3bc400e8b01165a0e4473a8ec717de37540148007001a00445978eb11062260479984d90eda2cac72f80530912037c0168d5b1026087c01b8cd519a6250428384310d1a015418f85fb1a8e10140ae81e712aa16cc019803a806f00040018d951ab6087c7998eb1165e3b1c1ec8645017e224401e803b004a3b744778d47133a267c01b818f009a02a2019c64500cd001e0038831165d001e00e8bef009e1db4000800306362cb433d8007031a2cac03b8521016e185a003c001009e39d45968053006600040018007049e02344c98b27165e003c0008003063609ec0c8801d17de03840794007806600a46ea800100060c6c010801d165a2c0433d86170072003c6ca80211de200745968b01000219ec0f28093029a2cbc7588b2b000e17e433f8610800f2cb45958293072239d40008941000e334c283844103b60c8c2cb80db0bf6016c08383c501060d1a003cd5b043e397c595841d1e663b1c00083d90c8a02fc448803b0222001a01cc035165e2cac1b88057005e204c2d884370ada101401c4057965a0e442c780390fe609ca029cb2b1cbe122402985b6809f260459740398002000c20a8724806700a40078dd50002000c6ca80211de200745808b2d07223b1c5f7867b164a335447b812307b2036432281ef017e0cb40198f33165e3ac44c0876d0072024c046861700fa013a01cc0010006365466a812301b22c9447b83d903de191405f832d165a141c18d83911cea015c12780810071015e0008b250006365466a812301b223dc1ec81ef0c8a02fc1968b2d0a0e0e4473a861700fa00e4122404f883a2cb42838e751656397c18980ea807300040018d95024603641ec8645017e0c6c24d871700be2c9c6a3841d004a397c01e40358c7a1c740b9403390622cba014cb2d004500960928d5b09720552010c109001e25cc010851714362cba010c01d0002000c5f780210eda00cc18d80251e6625cc0078ef116022cb41c88e751d8e19ec5928cd5012e141c5958e5f09120ebc5d983a90d6a014c2db8eb100522cb428383911cea0004046899301022c9c055878511220fcc01d804f11e100a617c8617005a061c03b80290dbd00ce59683ad16550096596824f049a0be45954021803a1b6c597400f801e00745f78b2f13022b8c26c400f8cf62c040128b2b165a0004252839109fa018420a803500062cbc24580b50cd20084007801d15fe2bec5f7898109b21db456f8b2b165a0da40198b2512822cac26f8b2d0756038c473869b0d2a13f418d8b2f094a10541c88b25102600e44098b2d07562c941c883730816069443f835514520d3a01cc81902ba05c44fc8a07140208ec06d825f0b26016c0c6831f0ac60b2c1be895304f100d6596809901ed00ce59382e5132600b2012c0211e66003c6698b25165a2c0427e801d072239d4763800115fe2fbc33d843d08721cb45978eb10cb22b9c56f8d95004a356c1ec89411656397c25284890756137c02985b7005a204c0198b2b00020c6c1c8876f031e1abc02185db00e6076430982ed082a00d437980750412161a019cd4701562244019873312aa1bbc0a1815c80671ffc060880b09720d4c7a1863504ce03e44478ecf0f8a196c09580911ba900b618d8b270ede05aa012cb2d00ae067c0e740218d462c0433d8b2d09fa17ac28e8421077e0e442c783b5165e00743968ae70cb22054342802504e61a0c00085c70a9a0c6c039400f965a2c04038806f0cf60e4427e800f091604bc10785f701460c7c0308001003a2fbc0108b2b0006164c5978033064e06344c0831b0d2a1db417a89b080432cb4580807100de19ec1c884fd001e122c097820f0bee0c7c0108001003a2fbc595800308960c9c34a82cb005a05fc12683c7165e19644c084d8805b0da40b9400f8cf62c045968391004200745f78039005a003c396819d0cb22cac30b8076805b00045968b01087219ec1c8802102e601c41de802d086217ec01c8b2f003a01ec3968a8d0b6219645738b2b00ee15fc0c68b2d000200cc26f859900e223dc0168391086217dc2fd84fd00aa0c7c03786a100f2079406a8941165a00040da814d05961fa40dd8803111221f203cc31b010209e417a81b5059500e6580843900e219ec5968391004213f400e800100f2003c5808b2f0cf62cb41c88021003a0004396865915c6185c0c38b2b094a1b7c049803880f305cc02a831f0e5a19645958293012600e2039c05f12d901c659683ab165501be596806f07562caa037c0790002035c59684fd072201bc02a808f063e0a4c595406f960219ec59683910042185c5808079165a19ec03785e70bee039c32c8b2d0722) (ReplayFast.packedGroup 6 0xc122831b0c26021401f8026810f000420083ff080610140018245063601cc47482930cb2194c32684dd090219ec1ef40858002091418d800300e61b2c3098617007e143c47481530cb20f4a00dcf330315003e0008b2b00360004595818d001e0f1c30b82cb0d95006e14986cb02e6185c00d40838cb601ae59786fd00d61f142ea807101050126000800306362cac02484df008600741d581730432184a003c00100062c9c0c4831b165601242b780ed0086176c0b9863d03f6023400340838cfa03e2004c4390011007600086530bae007203fc00109da01fa027c00100060c6c02740818cb214b202dc05b02e901fe32981b4802f1d5400b407d82f22cc203dc0f3166101e639d8b3080ef2cb473a8b2b1cbe1b0a038c139165d00960128b2680db3b1c478863480d71bf405d40679de22cbc1ec8dab1b2a18b46ad880b0e0201e2032cb2f08be0f62031c0450cb5013e14982cb114d013606088570e6101166d58692803f25bc00f805c806f2cb41e782550bdd008e1b28a2f0d8d007e06580c500ed006e0c38566802f000418d801b0002005c596806d094a007c1228b7f165a005c0008b2b00da006c25283cf0756126c358808d02ee10540cd86790b1a185c2a185410e85007e12288e88037007c0008017104a0a3c33c8b2d1656036c06e84df17520ffc02786cb0c2a006c0d084ac803f005c59680011656137c07186a3008e03ea00bc017165a008a00bcb2f003e2c9c40d8059002e015c03487cf0089005e5968b2b0912007c59380011cea014c72f80031b2a00dc778801700ce01946a381e701b22c9c2d986451b56050431688cf007a15640668062802f397c73a801f164e000c01b84b91a8e079c2d98d9501b219146ad8145002e224436884831de201947998b2d165612240008e7500a6397c6ca8dab0282255c2ac865b0dfa02ec2ea818b0cfa1e943e28eb0806f2cb4099401f965e019c597806d031e000402c8b2d003e0ca40388245006e05dc474876d0cf218543b9403781422cac2ed805905920dc401b800d034e01ac0638151166100de050817b009a00da025c1170001007e59583ff02bd006e00f801b009501e60368126806f010c01b406f80de000200cc003003101de0028460801f003c000405d800a017203ac22f1661007634a801c80e7000c3924071800616fa00bcd95002d01be016858a804b351c012400380060002036c003000100ce0198b3080bb01745984005800a2cc2035c0d3166101a63cb8b3080cf032459840658f9a2cc2030c11f1661017e2ee8b3080b70d2c598405993022cc202bca45166101565288b30809f2cb401089cd06d901164b8896f129900e625081fa806f0be43b7873e806b0004414881302d500be5958637047d00b600187250829009e046889480330c6c2ae856106e218f435f8172802b2cb41c884fd10660a2c00a400b800200e412083bb083a006401684b9164e009c7998b31006a000c5978319047a35246b78d6d048626044908eb11656397c022804302d6176c1bb8037005e139427684df107212047788b2d1cea036c0f689730606178c6ea8cd50015012e30a8415056d01165988005165e26046b78d6d09722c9c01c84670482009c0c784c71656010c2ed8037143a011404681c10075011659385db031e0c6407684150c2e15ac2b4865902cd00ee001824509ba196438b403989722c9c0c780030b7d00665978a1b003100de25c8b271656176c1dd8d6d048212841bb88c717662cb200ccb31165e25e400c8245000612e459383190c9218ec163850903ca126c5958043006e038c26f81150e2a01a43bd403789722c9c59585db00862cc459789790032063c5968037000616fa01bc24103b207044b9816909b900665988b2f12f212e4593818f000635bc6b688931132196456c8adf1656010c2ed801905b62cb4508897303b209042df4019964e063c18c8b2b01da0064024863c804f2cc4324863b165e35bc6b6889311322914013897313020b545968037058e016457e82d916562cc457184b9164e0e0c1be896503560ffc2ed8436806f009c01a803716622cbc4c08ae3165a2cac082897309722c9c18c8d6f1ada0eec50d803909722c9c00182450d9d00e6120846705260e1409b837d005e10dc39181db0e8210340ef831100b60cfc0944037804e27e45968b31165e2604597802712e62cc41228ae3000612e45938b2b09be00dc59584b9164e35bc6b6801f07fe119c0b383da806f1b3c1204027965a2cc401a8b2b004e137c5228445137612e459385e1048a000c18c8d6d0776131c17f809f0942024c44a4027806a2cc45228445165e12e4593831913020b5433d8037143a009c5964037965e00d44188b3113020b5433d84b9164e2914222824515c635bc6b68517164a211c2338a61026d00d625c8b2703960c640b58b2a80430f140108b2a806700141a584da805b08ac25c8b268053000c4c9876e80430eac06d401d89c206d200ccb2b00060c6c593856f02d6264c0e4804902e5005e36880ce801f01ac0c68566800f01fc0434005800e001417b800106362cac3e6816a800b00745f78007165e268c00289390a422cac1b88233164e20d445f4005965600745f78b2f1346196419080290002000c18d8b2d0cf600140408077011a185a002c007001e2cbc59680010042))) (q (ReplayFast.packedGroup 5 0x196400c401b965a09140c780a103920122009c001048a023405784f28023000400788290016001c039800d06ca002419d833d164a28bc596828f0cf20e44595804b01ea23340188012801f0004003800d002e091418d86f50dba0c24592833d0996133c5178b2d0cf21b4c1c8829f05360c742f38012801b003c003c00b0012000459584df001a01a424f8006801f00040088017048a0c6c00784cf0d821d24592400f8002004400b82450636003c26286c10e922c92007c0010022005c122831b001e132c36087491649003e0088001001601cc0718b2f00b2002400182451656137c00e84d5000e1a6c3a787530e92142c5928819130a034459685fb082a02141b4800f0102021a00cc0010006091418d837d06ee026c44a400780022cac039831b164e001c0c785db008600e2008cb2f00b2002450d8a12801b000418d803480170004595801711362cbc02c8009164a2cb40238a1b0a2d00260048059165d00260008073005e2cac596896f12e23ac4597805b12e6000c12285f90bee356c00c800b003e017c02e80330c2a069c32c878b001a137c00e84a50b2600b4004800e801b000402a8f33002e000c6ca821f165a39d40298dd51de20034077807b19a9003632280bf00ee01342ea801b0cfa018459285790e420524036400b8002005c4b9805b165e00bc4b8896f165a17e400c8f331e86000c6ca8d5b043e0d4c2f385f700e62cac2448e7500a6397c75882451baa027405f8077007a000400b8eb1005e2cb473a805b0bee0d4c2fc8d5b1e8625cc4b8896f00323ccc00585e700e62cac24480531cbe000c122831b007e038c4fc84df003a1294016800d165a068429186790b190036020800d00221b2c00783eb07ce013c1ff840104aa19645bf864d035a066c0dd8895090219d40f28095059e00ac105404180c62caa01fcdd5000636546ad821f013a02fc4488f431de2019401f400b8002397c6ea80031b2a087c04e80bf11222cac2448053048a0c6c0058b271a9205ac2b7818f03ce072427a8049008a3bc4041403d9d8e19e40098ef1007a010402288ef01de334c3f983a08027000433c80731656000c12284df003a129406e87ed005a003c32680750d96135c0094075848a013c200848107bd018e00080dd0fa100fe031806a80330004595831b006a17ec01f805700ea16c42b786a10032021c21b402f9656000400b807300b62cb42f885e512e6000c122831b0b9616f42e085bb00fe00bc185849b020203fc052881f0302104202dcb2d00b619e41c8845880b72cbc4b98001165a01cc595829301c9011e000824501c616d426f8046807f001402d40278002) (q (ReplayFast.packedGroup 4 0x43b280788003001c597805900120054000800d1ab6003c00b8dd50006365473a8e5f165a2cac244821f0c8a02fc448805300163d0c7588353000e3bc4597800900b200444188f3300d6196c002833b0162004c66a8379004a01f4085803a802b2c9450d85168027001c597800900b2286c28b401180022cbc5968e7500a63ac46ea80031b2a356c10f8645017e01dc0268e5f11220c6c595803506a63bc402280110dea000419d8b2f165a39d40298eb11656122472f83531e86091432d806b1e661f3c02b80690b420f4c59385fb072204d40a4806f075215140144011800239d472f8dd5000636546ad821f013a02fc4488077165a2cac24480531e863bc45928cd307b2011423e865b00e201ac33e8f33051203a40348d4900cd003e0038b2f001203bc66a874900f100360998b2c800f0004122831b001e20a4005800700e600344fb8b2f00b200240018b2d00360064000801b001a005c12280e30636004418684cb165a004c0398015004619e40a9401b800200340078017048a038c18d8011061a12fc34d8695099e006c5938b2d10522cbc02c80090c2a2f0c028878500022cb403983650006091418d8b2b094a036c01b8423004e23a40c6819b037602f432c864d0a5a0f4c03a40198bf616e454880211656129402588e90ae6) (ReplayFast.packedGroup 0 0x38b2f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080050000000800020000000000400a00090000008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080050000000800020000000000400a00090000008a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080050000000800020000000000400a00090000008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 84, 87, 101, 103, 114, 157, 175, 204, 206, 219, 230, 235, 250] 0x4000840080050000000800020000000000400a00090000008a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
