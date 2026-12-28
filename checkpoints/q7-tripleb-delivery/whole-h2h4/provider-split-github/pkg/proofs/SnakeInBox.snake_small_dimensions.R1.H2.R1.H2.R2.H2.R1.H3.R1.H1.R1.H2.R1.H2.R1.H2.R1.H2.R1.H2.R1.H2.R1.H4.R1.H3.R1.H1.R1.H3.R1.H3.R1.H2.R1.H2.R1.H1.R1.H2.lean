import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x159eac556)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a453889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be2844f89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1656c3584)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122894))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x63e)) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1822844f821) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(finish h)⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1606b9296)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15687c)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f8ee)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x14624c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c45782f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15d6b3564)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0x1021e43a869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x112a23)) (.fork (leaf 0x1e22c4578a9) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f861) (leaf 0x123896))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x107145) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2d452895) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1626bd578)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121812))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18ff1862e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x173ee02a0)) (leaf 0x19631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233448851)) (.fork (leaf 0x1922a444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121cb)) (.fork (leaf 0xfa1d439855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14a864)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722c454889) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1538f6)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10f1e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1686c929a)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1cc31853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x10d1b3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1616bb574)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x15787e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x150870)) (leaf 0x2023045e8a1)) (.fork (leaf 0x104169) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1c234466891)) (.fork (leaf 0x15224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15e6b5568)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x10915f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b45582b) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1558fa)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4781f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc48831) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0x20220430841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1662ac51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1722dc598a7) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1646c1580)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a163) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b9)) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437869) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee65ca)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae35469893)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a23346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1722dc5a899) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15aeae292)) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x17e2844f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0x15a2444688b) (leaf 0x12689c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x165ec4586)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021fc3d83f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1131e9)) (.fork (leaf 0x1c22844e899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c63897)) (.fork (leaf 0x340580a012223846010) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x1e62cc49833) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x160eba572)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16fed829e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x18628c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa25449815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15deb4566)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10415f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e42c839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x181efc2a8)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1161f7)) (.fork (leaf 0x1822c457891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14c8e8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45582d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b5)) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1518f2)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x10e195) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6704e)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15ceb2294)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56831) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x161ebc576)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3446788f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114a27)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18bf102ae)) (leaf 0x1101c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4e891) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x172ede2a0)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 62 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15eeb656a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1857032aa)) (leaf 0x1111c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea35469895)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x1722dc59837) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x164ec2582)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c31847) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bd)) (leaf 0x1d232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1776e75cc)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15229c52889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 56 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15a6ad292)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x165ec4298)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x160eba296)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10218428821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17a2844e81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0x18624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15deb4294)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021e43a859) (leaf 0x11f80e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1141f7)) (.fork (leaf 0x1622bc54831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d44a835) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14c868)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2b3)) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x151872)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646b859)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14a8e4)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17def42a6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1686c9590)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227448821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x161ebc296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1578fe)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128820))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1508f0)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c234466851)) (.fork (leaf 0x19224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x1ee2dc59837) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15eeb6294)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x184f022aa)) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1aa34c62895)) (.fork (leaf 0x13e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2844e88d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x164ec2298)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6388f)) (.fork (leaf 0x104a07) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2bb)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f891) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1776e72a2)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d639471863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ae35469853)) (.fork (leaf 0x15626c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a839) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15b6af292)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1be2844f88f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d86a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1161e9)) (.fork (leaf 0x1422744c821) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110a1f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1616bb296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x188f0a2ac)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1706d929e)) (leaf 0x2023045e8b1)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233464851)) (.fork (leaf 0x13224444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15e6b5294)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10815f) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15587a)) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c457891) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220438841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5382f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe618c29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c629c51883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1646c1298)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b7)) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x176ee62a2)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a23346588d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15d6b3294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6985b)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718a5)) (.fork (leaf 0x17e27c4d897) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1822c4578a9) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca592)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346584b)) (.fork (leaf 0xee1cc31853) (leaf 0x11a804))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16629451883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1626bd296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3446788f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x18c7112ae)) (leaf 0x1151c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844f89d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1736df2a0)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234466851)) (.fork (leaf 0x19226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1cb)) (.fork (leaf 0xf21d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14b8e6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1021842f821) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746d89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b45588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x185703604)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e2444788b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456891) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14f86e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422744681d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467891)) (.fork (leaf 0x18622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1656c3298)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122814))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17a2b45282d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bf)) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16228448889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b839) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60484842eb98d20f7a174c99103850b862d682e085cf1f0c3e0814a859f264416742e5975a2f5a171c69d19161a7a170c85b0c4a1a7216fc7bf0f7a052a16ec8a502950b6e0e5826285b31c5c57b42d381fe1d12167c98f02950b363bb8c970ef10b2e42582aa85871d1464b8742857f2e0c5c38c08857b22944a042bb93ae32ec4e8427f84fe2fda15cc6f317f10ade14f826c856b0bdc1788146812b02542f88bf6826b273c09a89d4856705c43d986e50db90ac6096844a855f1ecc5b88b56855b09e40de8268855706c413642a3907e211460442a197e2024413c80d0852719e45f8427393be09ca148ca2314363022141c3f307b20a061c88393028d09fe09c89b504e7278c0b542618cfa2fc212fc5090146088212ecc510fa9096e4ba8979029509661158c3b044d095e1f98bf082732fdc4d881391369094e125825187120e140a3424f97e20ff404380cc849b14245fd424b85f60792124c38f071a051a123c35b06c205a2122d0b12181074e0e98ee68487074c772424183a63b8a11fc1d31dc108f60e98ede830f061c6fe423b830e37ea11cc1871bf108b60c38df68447061c6fa4193832637ba10ec1931bd908660c98dea842f064c6f442138326379a0cac1951b9908460ca8dca841f06546e4420d832a371a104c1951b8908160058dbc835306a46b64203835235aa0fbc1a91ad107d60d48d66815f02bc6a34197832e34da0f9c1971a6906660cc8d28831b066469341899a3206240c68d0a83db062468341eb97d20b320f4c89717f1079e5b885ed0fa907961f583d883c71e04640877e83bf18ec5dd882883bb2fc402480cc83af1e14375874a83ab1aec35e8c0883a73b6c0008edc839f021c03e41c395022a0c0a5402997e60ca40148330835b1d2c63c8748834734fc6a080978bde025c5fb41959b8205c46e141939bc63794097c12f17f5063e6e78c371ba1062e6ff87191c01061e6f881771be506166d68dab1b0630c46c2400b9ae2002c0c881a91b4e06146ae8d6d1afa002c0d480af1b4e06146d48d911b26360c6c28d791ad606b46ac41859b32353c6178d508017070c0e781a91ade06446b081a31a9a065c69e8195030e062c0c78193030a002c85f90bd1999002e0058cda830b06146744193832633ca0c7c18f1a01062e0c58d10830f061c6904195832a34ba0e7cd711b01070e0d48191015e36546cb8d831b0a35c46be8d6d1abe06b66a38d3f185235020c4c18919ea05b467b4189831233e20d4cd6302e635920c8c0af0346352a057c1a9035a06440c681891a36347468a8d091a16341467c80af19ed06b60cc8d2a8353065c69c41a3834606640ca8d2c8347065c69d41999a46000c69241979a6205bc6994195830e064468f41878316061c687418b831e062c67f418f8326063c67841938326065485e90bb199506560058cd8832706146734191830e063468641878316061c67e418b831e062c677418f831e064485d90b9199106460058cd6831f0614672418d830e062467d41878316061c676418b8316063485c90b7198d06360058cd4831706146714189830e33ac0c4818b216a42cc661418b801633420c4c18519bd061e0c38189216e42d466241898016334a0c3cce1030b2fb466e400b97d2333a004c00918ee002a0c1c00918ea002a0c0c00918e6002a0bfc00918e2002a0bcc00918d6002a003c00918aa002a002c0051832001a0bbc005182e001a0b9c005182a001a001c0051826001a000c0011822000a0b8c001181e000a0b7c001181a000a0b6c0011816000a0b5cbef17d630120b4cbed17d2300a0a5cbeb17de30020a3cbe917da2ffa0a2cba10015050e5ce800a82832e64005413f9182001a09ec8bf000d04ee45e8006827322ec0034137916e001a09ac8b5000d04ce4598006826322c4003411f90d6002a08ec70b000d046e384800682331c1c003410f8e0a001a086c703000d042e380800682131bfc00341078db2000a082c6d70005040e36a800282031b4c00140ff8d9a000a07cc61d000d03d630d800681e7186400340ef8c2a001a076c613000d03ae308800681d3183c00340e78c1a001a072c60b000d03762e8800281b7173c00140cb8b86001a064c5c1000d031e2df8006818b16f400340c38b76001a060c5b9000d02f62db8006817716d400340b98b66001a05bc5b1000d02d62be8002816715ec00140b18aee000a057c573000502b60038571000902ae003856f000902a6003856d0009029e003856b0009029600385690009027600385670009026e0018565000102660018563000102060018561000101ee001855f000101e6001855d000101de001855b000101d62a6800880e70ba4002407185ce0012037c2e5000901b6170800480d70b6c002406985760002033c2b70001019615a800080c70ab40044061827e001202fc13d0009016e09b800480b304d4002405582120002026c1070001012e05e8004808302e40024039816e001201ac0b3000900ce0588004805f02b4002402d80ee0012015c073000900a60388004804f01bc002402580da0012011c029000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8e42188f06847310ec78a422d88723c8a10cc219045a10c4782422d88763c4a10cc4391e41085e10b821908623c0a10cc43b1e21085e21c8f1e83a7074c10b845d1d95085e0038ed8841b090c106845d1d9108360038ed683eb09040fa845d1d8d07d60038ed483e708fc0f9845d1d8907ce0038ed283db07b411c81991bb208620f6c18b1c0d068e0d1822d042e08346ea41a3831638120c6c1f5085e068c0f9818d03da10f2271c59700922fc2270ca7f0dd21ecc24f44df9f9e0fd47e6440d877e0dbc0a585a908190dc62848bfa824f05bc0518370822305c40ad81270221136e0b785dd0bad01f60b7808500f904de3c4813688072c0c379874a874b05bc3108402873b08c408b83a507390d960e382990a660594137434582da1032172c1710689048e091836482f305e44fb8a728013002417244d782de0c5a269cbfb17160ac2155c279055512a62548009081214942a7426197e219dc642826089a30994620826883070fc40c1848d0a3a14fa267c5eb02e620244fd861e899b218c0048b2914c62f5a05fc173017d112e2258bfa876f0edc5fb44cb80022202264c17f166913165538bf8830306045d144c3830614fa068c0d117e1130633a8bf0897f05cc30f44bd93662fda160c001058112ee4da8bf68973000c2e244b782f229ca259c17102210ee61dc8bf6877b0ef45fb442582f210921ddc3bb17ed12c60bb870e894f05bc03e40cd819a2fc2067c0cf17e1034e0698bf086530ca45f9403182da00c2193c32717e50bbe00282ee889b11345fd445588aa2fea229c45317f511462288bfa893f05c436e433186622fca197c32f17e50cae1958bf2893b2aac5fc449b955a2fe224cc18317a1125e0048bd6841f05bc2eb41f78012153a024c04917e5066610781f71b6a36dc6d68dab030a06640fb8db51b561acc6d6419997e203c46cc8d9d1b1235c40cc41f783ee125c24c81f71ae206646c58d7303ea10bc0d181f3031a10f40f68d03183e341224cc1f71b0a36246b88198892f360c6c48d71033112560d8848b853209ba1a9cfa306a63e92241ce330f1a38d223dc9f713f6302221ec43d1a2d10ce219908488f310cc84141f783ee368a0d1c1a31a8510be2178d5288ef0bec17f8b2515d5108e0dd842288e70fcc5f9446b9ea60d8c7aa442382de0e2421144699d0a1fec74344679f4627947d2445f800a05a222ecec1053a3afa22dce931d2a3a147438e7918a639c2196c32d17e51166096845288af2fcc1988c1d0659095e12b81dc889f2c0c20f44498a5e09ba223c3dd18b60f5a222cb2506de2baa221c9e113ba302206acbf101aa30740684441845e08a221fc4ab029a121a1dfc71d0e46052a102c27d04c906560aa826483270efc4f28bf683231cc4399814a831f113c5fd418782da1602057c72d0e4e052a005c18f087e061c0c981971bc206540058d71015e35e410281851b19002e1028185032236446d2800b1b7d10fe0c58e0a831f387c70e843f031e383221fc1971bba087411d8211831638220cbc211087e07dc6d281970322364a21fcdbb03ee36846cc8db91b5a30cc6d541f7832e363c6b88199831235d20cbc189015e35ea0c4c1f7087e11040cb8199087a0622220c1a31a8910fe2178d54887b34542d78d12800f3b340038ece88773c2c0028f0c88732fcc78c82ff1e3510de7ee8a611fbd10d65fc9055162a415a219cbf921022dbc83f4203a142060c85141a9a15200248554191815e35fc0d4842f03223572057c2030866068c0574433885e35620d1cd3f03462fc40498d4088633bf44548efe885f353c3048d508847022403e442182d605cc0b441378b1e1d32098cbf9026e04c4551441b92ae106a20fcaf319662bb220ec5e70fa9106e4ad816a883329d420acb0315e110461e083e4881b188c2c48580880726142f085d6827f2fe44488aad026e04fc4a14401825e18243f8822087f30ed41fbc6210c46052a1c0c38117e50f9647088e707b10f86819845b2069032e3bd83d1019605aa1eacbf9155232a455543d381d603d434f43d18eee04243bd43cf87060de40b443cd90be1bec3bb43cb824a0d921e4caed19362bd21e3cb6f17f10f1653b8a7902950f061f98bf2876b1a8407383b38d5a05aa1d7c40b07b506d60d981b5028d0eb629983da875712242468c06875319ec5f843a5985607fa1cec231022e08021cbc1c702ca14cc14c8262871f13e411a81fc86e72fcc244837706610dc60da807c822708c40d9811304010dbe46f88e502950db65fb89b5195226da073c6a101ce1a721b5c24706550da64d88bf686cf2a945fc4365846208a202dc221044e016c1acc23302d10d5e04880cc86ab27e44fe816a83f707ec61381fe82872d7c4ec814313ce30221a9c9f513de05aa1a8ce391c9d0d3e74282371d0d0d364ec8c8713a50d264dc8bf685a7276464489d68203040416943478e360d1637386dc806f00dc5f94343a0d205fc83542cb906e212c1658341989e099219fc29705b50ce61ed8c6507ad0cce7bb8f8a864b3fac0bc8fec8647422c19142ed85da4252191c2ed21250c8642d886505b50c7618e86a2863f099c6258262863b31fc352431b8e8e043c3a2431994ca16b417143178c42175a18ac8a313ad0c4e38b8b2506172bc46608aee86131e1c3c58c0885ef27c460442eda11e)) (q (ReplayFast.packedGroup 6 0x25022eec14b015e1bd42ee42c185ae0b021ffc64507fe2fca322ca3f17ed190e01f80308c83181c171463f8d6e1ad460445ef81ca17ba31ec27d02aa099a317c7850df2078a305c50909d501fe04f807e840f0f1c03e8085040e07f2060c297018103ce07480f30d3d17465c3860a83471e140b540eb939e17444ec80eb02d506263c3877a81db2e2430389ce81cb03b4072869e830b06240c281a28c3f0bf417c81ba8c3b3cc47a3461b9086079a30cd033157e40d2012c0d1004a03320d0ce33034238d230bc603029517760e185dc8c2b2fec0c78c5908a5184e4f185fd13a9184680990268b97172c3a4460f9cba3992306cb4516822baa1aacfa306aa3e9207cc0eb01ca12ea077c0f901de12ea305cb210011071e0e381c9028d06ee0dc81bb028d18164a28cab128d17de7bd8f828beb143c5fd45f38dbe127a2f8cb5b19822d622f7c3d30975025604a85ed019917966d68dab01fb03dc07e81688bbf127c0a545dd82961b8424f45db82d609cc45189da8baf3e6c7d8407f80fe129a2eac0a7013a02f406545d39dd20b2477540c182be098a05bc0c1016e1a7a2e8c8a313b204f44a445cf8b9e09cc4ea45cf991217fc2e045cd87de0f62061c74501861d2a2e5cc8f0e8d064e0c98168819302f4064869e8b931fe40b545c787ba317c1ec45c59cca39e22e1c5c31956169459289468b87169459289448b7f296c2df45c184e605ac45189d88b7f181c2d6869c8b7b177c10745bb87de0f722dcc3670232126a2dbc263187a09a22dac6a7190e1a822d9c6ab0bfa1a8a2d8c603041d13065f885ed108613022d7c275051e09a22cec8370b2116664b0895d1811165e5fc86f1162a1272164c1e905922fda2cacbf30922011c1944227844a30e411345939062164638988288b1b1ca4392814a8b172c7c3c5877a8b0f0a5c13745819282251409980ca8aff1c7c38d814a807700ec0cf457d825212ca2bdcb15005115e65f885e90d560a4a09dc49d02760d9a2bbc8310aeb1c8441441b584f206c41374111828e06d408845738bee136a2b8cb6d16ad025e04b8bf086af1c845818af682c70bec0b1419f97e20a1c1ab419d833a067c0b4456f852e09f40a4826e8adb1c84227456b96d629d45ab4163807a058c01845698c66083a2b3c30f0622051a2b2ca7d14fe052a2b1ca7d0ac32294265453997e203dc04680d08a2f40dc2174515a01e408a11fcfff1fa608fa289cfa91f7914467bf8f988a0f3dfc7c945059eb23dba280cf2d1e8510e67968f48847b08f421c44fd9d163a7a27bce8b1d4913ce1248e7489df398473a44e99cc239ea111c2231c9d062e0c58e2a89cf384471544e58316389225ace111c49117621d90390a2e408221dc4370a2e409221bc437087614548004437886e404221dc43b047e144c7ea443b886a14447df4435886a141c7d54435886214147ca4431886214047c04431842e13f47b8421783e611747ad41f3800e10ec7a24007886207cc10b80071de110c62188f2e83e710cc0f984f71d6d10ce21084f31d41108620984ef1d19104e12484e91ced092612484e71cc5092611184e51ca1088e10982231c75084e0c582131c4d073e0b780130492073a0c5c2090316384a1c1ca6108250d1e1c1895912c60de421043179322177c0b787b50c060c5a168c17114fe1f041a34245896a0b420c4c1890a71068e0c48d9d034610d46d94209831208241228d9e86870d0c21945278686149a290c5210a4d157e81790448abb40c4821455ba05e410a2acd0072039155e803901a8aab3f2412145539f3e3eda2a8cfa11f69153e7cf8fb48a9b3ddc7c6454b9ea23d922a4cf511ecd151e11c8f3883a73aac0e945459d5a074a2a1ce831d2d15067408e968a7f3a0c74c453d9cb239b2005c00b1c8d14ee0058e448a73367410441898a7206246bb45399ae6362a0d4d099035108ee84b81a8843b426484e4211a12e42720cbc1971c5d07b60cb8e2c8017065c0058e30833307b470a41978a72084411d821d0332065c6ef453983da386a298c1ed1c2d06a684d81a885db42341764433a0fa10ca293d07b086511e683c84788a4741dc23c4343a0a60d0a290d051068510f6827843c8a37413421e442fa09610ba28cd049085d145e80684378a2a3ff2121cfdb048509067ec8240864b3f5c19284371fc90c961928ff28a2b144c28a8fd1086e3f8228ac3251fdd144e7dd85119f4e141e7c885059efa14067b684fd9eae11767a0843b88623caa11ccef9047108b677a822c84333bcc10c44399dde085a218c007087210ec77684311e0110ee21d8f0e887310e478e41d39d7a074a106cebb041907d675c81f4847b3ad40f9400789ee08f40038eb308ba3b0a003c0071da113de74e84f39d1213be73984e99cbe139e72684e59c6e088e71182138316383a104cdb10345062e21a818b0446084c6e98daf0411062e0c58e02886b366c122cd731b0d0636682818c8407340c0c641a9848a06a410190a6835306a48574245848a10d410190a4886b06a485643438686419c21a905c86870d0c838443d887a419421a905a887b0d0c837442f885e418c21a9058885f0d0c8364243848610dc7f44243864a3fda120c241086e3f9a120c3251fe908fe11f84371fc508fe1928ff0847308e411f84311e1108fe21d8f16847310e4792422d845a) (ReplayFast.packedGroup 6 0x3cd2120cfc704810a36146884b17e10f161e287ca8faf09e40dd82688d031a045fc46dd8c4a1b7239ac53304f2057c2c340099646002237fc5370dfd1c1624887048db32e242fa86d88d87029436146af8c4a213c35786a08ac7263c2b145698f5a178c2b4445997f6142422c42a197e20fbc15041cf801a073a182c3050fad0bc621682f08def169c39a446192b20f3c4b186f687c340cc81a83e108c1131621584c48ba329642e844e78a62139a3f2c7b50f661f8e47588e902951f865308a4f07b91f765fc8b6b02751f6e5c48b5a885310a421581468fb31ebc5ab47d788520b023e9cfc504810abe54182ae8fa316b43bb47cf80ba00c23e6c27b04e2301a3e5c14b015e1bec3d2849e8f9329d45b58b5e8f8f0a7414f8b25015e16ac2c047c592ee2dc43dcc7a90cb91ede4bb8b8913a91ec627183288f431624381449f8dd2127a3cfc35d06611dfe3bf86448f0728cc25b477f914a19523bcc7890ef91dd614c825889332df424c4773818e02e43c04771853a16da2f9c6f50be51d563aa8bf88edf160c0c3476d88160f8a2aac5550aad1da67948f3087870df41c08c0680670f0c2338bf6805f00bc01981fc81ab2fc404580d483d70b240f546eb9f5a0c963758fc10649012e55a9034807300e402581fc806b00d402081fc80b7007c00b829900b50a4e5f8829318f20ea20d1c78903451d9e4d389ab06cd1d9608e816a87873e8c1e18fa48d2b1a5428d476396f212621c0cf5307023d521becf551ea60df45f947619ea6318c7aa45138a2608fa3afc5ad12891d7652a875b944a28623acc14f02a6051a3abc0af15d51d563788b0306cd0bfe17f8bf28ea739e474740f197e23614078400990c600221acc23106b1114e1c384f509d501b6225806d08a500ee5f883ef00762fc23a6cbf90dda0d9a3a1c7850df21dfa1c6c9871316052a178c38d058a0bc4160474182ce0034180803d0e751cfe0d8838e8e7700c40a347158b561c5439cc589030d11862308c068e6b1c541a2473397e60cb462b832a8e63149480b457d8bd205aa231c46317f513160ad857c89671eec5c48b6086d71784445814a85930b245f9409786d62fe2049c093012d126e335800302d10dae2628c910935063e021812197e60bd41b5406197f604842598061031d042e085877c8e5b2db45b04729845230b4112471d80860caa387c04302d11c3679e8f5f1e521402385c3ef0716171a31ec0cd006a033a0d7c5330c79062642a8188835738cc71a81ab035e05a21d9c6ab0765017e0fc805f03f91c265f982c706611c1e2d686a08e0b2fe43788b150e891c0e3788b030e89164e42d859281e3061410480f11b311c0612885cc8dff14bc2b5432797e60c9c62e832e8dfb13d41db46f782ee05aa0f4cbf716e207a232bcbf70cae12f221dc4df0cfe06342e9867d0875155626f8554847f19fc26f823e8a2f080c28b45198406146221bc67d0cfe137c0c685d3086e40a2192c4df064914c633e8530847b174c11e40078cfa174c0c680071e9108662e98218884319f40c684211d4908b62e9822c8a8f174c2a341ed8cfa07b20ccc67d0331062e0c6867d0315065e33e8196886306342e9867d08623e4a0f9c67d0ba606340f944f38cfa063427944138cfa06342094217831a19f42e982171edd13960c6867d09c910ce33e818d08651bce0c6867d08423a7a111c67d031a088a109c67d031a084a104c67d031a08220c2c67d031a0612124c67d031a092473d453d801614f2290c2030a410d0e10183428a4f080c293443d840610f228dc2030a35156633f85588aaf19fc2ab424189be0902121c4df1f96090a375c67f2005149633f9004894318a4316814a85531434250840f055214940fb46e18c5218b40e1412b825612ca36fc29905551b7641986ce8db705640ae81468db32fec36bc12d04511b560b28167028d1b4e1a78e928da32be457f8c088d87029c2d083b4826f04dc2c787890d851b3e42d872b10511b364c1898502951b2e03781688d8f1d34361cc910e8d0d1e7a983471ea91b065f883f3007a033235ecbf306c2010c19744d18a6e2edc26842fd85f20bf40a346bb8f762e245aa46b58bfe274a351c27909a11a6e0a782048d3336b43598daa849714cc125469785721bc410046818aca1a040a5426b82be0a5c1354695a0821a4e80f90268d2322440b5468fa06619ac81a468d853209a2345c18d0cfa084c24183508d130cac1aec35d06be301a343ca4f1431034e5f880cf184e034a2cdc59b0b0a061a0cfcbf1008e0ff40cf41cd8f5e073414b826c8cf70bb429183230cf51a1613c852f09a11a0e2328bfa8d032fe45b5867991160d9a29dca61149e0ce2005c67d0a761a0471081a10cf2002a340c1ed001506860d08e0c8cff3fe45428ffa8cfb373c15c8dd084072c94830418d831a138c10145d38ba62fca26fc4df17e519ee84f81a88cf306640cb46778c6a1804107467582aa19ce25184868ce3128c225405180a200dc018466b957e2af40b540f19b5a03c46d546398c6a18e40a54669976a29d45b0413d827a04cc4ec40bb8176031c34f46618d4602e434e465d971217c232dc6af0d6230220f4cbf703d217b41b44657990a0d222d1c16b0b460ed232acb250b5a02bc2c04653894a121a26bc60109ad19460af8647853e0c7a322cb250b5a))) (q (q (ReplayFast.packedGroup 6 0x52c2b4c6030ad123fe2358f26806f00dc2d68a5b10cd23f6280850491f72fcc1f983288fb32dc43ec406384c6018c13248f9837e0a6413148f78b5a322c52d88f70c421dfa47bc5fd0d3d0286050816891eb0a6413148f39ea616647aa48f185ce1b3a477c58f0d5a09822bac16d029510363dd857482db05b420648ed8cb60982464c71716062012437ca5b10dd1c5603b87148e8f0ecc13046b593c61ad2361c7890b1e1d1a32ace210d8517ee53080af0b5a217c18c83cd0bf60dbc32a4645880e0f9c1ed41338c8a04cc1da48c787fe28941ec47998e4e1bec43e46c389ca1b0a3c9c5ab030d1dbe1ff8a2507b51d76147826e8ac3222c2b0467b887a19ea135c1b104d51b0e2418350809f25cc02745a3814e168a26bc5e109ad1a2e3fe857c8cff1e4c3cc816a8217046c08540c7818e040c43f467d822a06ca2e9c5f50a122d7a2cac85b0b2915661d986c30b42148e64386a689bf1f8c5298a188323167c0c8876f0295031e52d85ad0d3a036c01bc36f006d02e605c80c70ef5117656f8ae516ad10d65da88e10eb900de2d68a5b01ce1dfa018c03700610e2e4ac816a847f148c191418d871635c44638559047e174c0c6867d086a3ef221dc8c71ae21a2a217c8c71ae20e2c2ac843a84070e2c4638d710ab2080c33e867f09be174c0c6845d085d10de1c588c71ae2156421b450587161412003c8c71ae2156400344219ae2231c210454d87161532199c38b0665062e6b8818a88630e2c6b888c70ab210c2279cd71118e13ca209cd71118e104a272cd7109c910ce6b888c708651bce6b888c70de5088e6b888c70445084e6b88212830b35c40c24351918e0d42124c8c71ae2092229ec8c70a79002e463800b1cb239ba176c8c905d90c8e464832291cf0e2c7b948e3918e395246ec8c71ca5207e1c58f748c63296c3bf404f91c218c2018c04f00610f5e20583d68fef271c40f479f87e21e7a2e4c7f70b911a1e52d86448c6328945e086310d0d16563128a5b0b66168a10bcbf307e616520f9c8c7071635c40f985051196085a33dc8c90a4e19ea46dc46302e619aa43dc8d710f52366581872115d9235e5b5809117ed23562d680e70b01234e2d68b250ef513de27b81f48eef04bc3bb48d196da1f62467cb5b197e1b12466ca550e0d221e073888691973cf43b048c997f6421c287908887173da41c58f6912f63daa1c5cbf707163daa22dce7f08b5231e72481bf1c951b4e7388e7d0da523161f983d8808b01141b087329187011409048c18e6240aa047c39d011d22fe27e823c811f0d640b4808f040122f614c85b6917714cc06044cb88160f6a1c6c14b071a132a115cd711b321a64109420986b208aa078cd71041203c2438ce671cf221c245cc5ad14b6252a45bc7cb1e9522d63d587ad0295082634c8208916705bc0a548b182be161a457c093012212f2330c2731382271c33048ad95e632d4578436b97ee195c1b5836c915700fc27186c6914f0a7440b831e913f14bc32043e9880a0fa41ed43f187ce0fc21e7cf53079e3d5244ec1f51d1e3a8a230cf5308c23d5244ac89516a9226e14c8899836209b244bcbf70bda225a0fac55903e908f62ac823c841b156410645458ab215120e9c55903a507ce2ac81f2842f156410b489797ee2dc41b44895993e2d7a3aec6270eb9224e1fe8bf6911f285c1ec488d97e60e1c1f583e491130a5c131488794aa16023abcb250ead220e13b858691032dc44bb8b5890ff026c04085ad101521f653c849e8c1f3a4c22d84690c1d21ee1e38b6d03f1118e231868302d11de62d2877890f3124c1ea48779146277c16948758b5a216c1e848739ea6258c7aa4871869e3a3a24dc68309351d9606187650e9516fe42f85be8927124c5f9486f8c261702436c5a50f121dea2bec57d17ed21ae0d186f1035921a65dd87af0b25126e231849a90cf180c34e457d8afa09fa3fecbf713be1ff2338c67117f5212e03c80810e221b9c37d884a90cb29fc172405b8142016a117c235045e301a26dc5f909b5218e3d987b502951b164c98b548af32c0c5fc43a997e20ea463c857882f31b140bc45599d620a3475741978ab2065c4298e28832f065c72048539c6638d46238e20909715942ef483f870e173241dc27702aa125235fc6b90d7e05aa41cc5330671041e06e8107029506ce0d9842b025520d653a8bf8905f0a740d8826e85632fec28482b0905b18cc31b814a904729d41738b60903f178410740bf94260bfc1ec403582d20d64047802f806a00e401780be903b14cc0af826e903709f41a04815853a16b43bd43418682099a407c4bb101b0fd45f9480b815e1dda2c3c1b10b0d15d65db88590c4a15d2404c6251051201e59282d885ef27a417b48058f0a1bb43a5480194a61ffe53083da8ffb224432b47fb826e173a1a2c07b06891c561b7871487e30fc4603464184f209921d4cbf10bd21aac1d443bd94b619020ffc1ff185608021a2c3bf06890eee5fb83bb18560ef23fac4fb0985150e5b586888a7f150c29f8e851d0e39f46298e708fdf2fe45b683668fdb06f413747eb83961a32344cb5719422d7a2abc6330c6e070a292cbf307561a22121c2430a490866121855683eb07d410c41ed83da39022acc1971c85149629285588473149480c422d845a174c11c8f3a8fd308b479b47cb845a) (ReplayFast.packedGroup 6 0x29d45fd84c5057205c45fc887906ce222c0a5845911b616143c48748938314ac1f9839512e60f624d8c52b136126fe0a6819d033526f647c86c3100a05aa455c78d115526c61838163050520265f88625106e0c6c21247db85aa05a23a6c35d07560cc23a3c765093910965f888370e8d00be1ac802f02d10e9e41b880880e31eec3ed406b82be14cc243402b8e9a2edc5fc8bfb025a2dac33b8bf1106e2fcc4bb82c9095618944478297054e245c54286bb16ae174c0df8295024608a41198235048e01ac1ac805702be20740cd8b0304f6069401589b1180e0fc41d38405084901ae038806a922f2fc414b8625106e223c5fc8bfb025a2dac4bb856b037e1eec4de85f516861b6430a8221012e08dc304866b13c61aac48b49bd92ee1f245fc49bb97f226e658184a994ea0d9a035c06b08990a16603822f050a07f21cfc39f0b990a9e28682a7095126de454834c9203096c48046938d2640ea025c04b206507160e2807c936b10241ed408b816e02ec3a4402f811600ba2cdc59b029526ce284812d04411b5e28486d68ea739943a9890e887f124421f49af89ce120c492474d8e9a109c5fd474d8e9a0e1c1ca89b28e9b19dc5f8852b0c4a20dc164888f17f22dac5818a750e9a26ba4d9c5790cee2fc441b82c90c4a223c5fc8b6b14ea26c632b874d04e526be0db82c912ee09cc32b83b10c162fea0b1c05d02c526b653a84b2893f2dfc374849f0bda20cc097825d04510836747820c8ff31fe420e49ab904a209c57549a9808e0fcc06749a796a22d3457544699ec2153212fc8bf08d2097a4d2c3f307b1268e04e835493432294343499f8c0e27524bfc25112fd125e139879708850c0e5288b8d10c2125a160c303058124d613b81bb04c9087610e81a88b1b275465589d2879b16b452d858d0b7e0f344164867836e114a0fac4f7126a07d2392c5ad01cd163642d87250b1a20b44334559814a1562120cfad0481267614b8898910f216c52a88869337055440d49998fd23d2a4cbcfaf0481258e0aa87408bbf16342ef467d8f4a36620a8c1510cf918162d289630c09085e5f982fb042d0846108823a83573ca45f9891b11ce3d4c7aa81ab0a01265605c816a8f2336b435f8daa8f1f1e3c3c88c088d6b32ac35a498d8bd617fc25f456194ee15824c5c1850969261e7b088e293073e3c2834981870e25fe1f583d892fb0e441c9892e8a33405481390410a360d0c1088519047525ee02383f3019925d627a809103f925c645f843892d7106c4b543bd8b5a217c1de494d829e253228cc3230a3240f44b7d0090a2921fe72e8e6509d221fa4b6cf9d1f61097e72e8413069e22fa0e8c1d104bd25ae36484b686f7278c4eb4375845e0dec1ba425f854a097a47cc0a9013a15f244fd033093640d2334cb890cd1093e178824f028d212e2d0877a85830e4416041918c5a01dc0c847c780f601dc3e342eb944a0baa206c83708191d060de889e8a8b026c3de884a801f00440078740845b151411641d383a608b22a3c5450a8d207e0e98546843b0bb410e421185da08422a6c81f0a9923c640f8f8891c7207c7c341ed83da238a0cbc19711c50836754820c91bb38fc46e48ef976e23c2411cbb71045177643185dc911f23bc5f8443592fe10d2434c7af11f115864ba85608e2b01e438a4045808a2fca41dc537111d1e96299883a8f3318ec434434580ee0d1239ac297102919de0d887348be7260433b44f38f4a1e620bcca3302f1041e38885f2816702cc083423d89e608f24a2c1cb128924c66d68dab126217924b4c38707de171a093cfb11f1e3e6a044c089024d1e0e52487828ec728f43b146f38de608f24b3c36312150fd60db81e104510bae1fa82eb0edd24fe74784f690e324fc438437586ea0d624b2cf8f1f2d25761ea82b903f11566053855892b30e1c0f24421946630220fac42103e911260e582990891226613b889892af3e147c78f9692ab0fbc12885c692a717f425f48bd836222f2291c3b30a460ed24a8c35109d1253e17983ae929b054c14044fd8532072c2db44f389e60d3c27e488190c6220226fca250c4e137a484ca951211239e7af88e6928f070c3ec49458eb2122a49fc9351d1d24f60a381c70255180617e86428bf718042fd493b824a05a2220c85f088124e642f8318926f23ac47483c48fb32edc3ec493588d239c23b0c761047924c600286be925f1d64132492d91c22482439c23920550de67a9895d1ea906ae4ac8379047a06ac3b0c47909f90e2e7a98f5510e60e2a386c8e70ec21c3243fc34f1d1d110637d887e852b0a54220492b9d4e0832493d03308c640d2492ce3d11b924865778cbd15d520d62bc883515e5247e1ad87088a8729d42a146778bc619da48ec2ff11f5246e7ae88e686eb0dd411747a7896a0d420e0c1c1038a051a33bc7a70ced24661a88e66922f17a425f491590b61f4223cc35109dd0c8e23c83228a0b140423085048eef3ccc7a346a78eee089233fcf5d11ce3e0a07cc6ab01f21a9a0d5ce331c6a06ac0b9867e92273e5c375491196d62d82487cea303e90bbe0b4824705dd24361a88e671cf1242e4858bf28f3f2fcc179879e92170cc4610832e886710cc11e4909952e0d22483d03311b640d2482c7850dda1d221abcbb714ea0d5a2b9c6330ae5125613c849492072df45bb8c089203)) (q (ReplayFast.packedGroup 6 0xb9c04c454b8caa13ba0c9c6f3032510c62188fa28a9315242a588cb1e9512d607884b4932b181c3adca5b0d510af62b4836f05791a9e4b9875a8bbf38a4492409b92ee174a040c0790102026c3e085de8b23215c2c84093869220340494227844e1a9a480c1b104f209a215eca5b057a24024c6cbf712e60d22442c58f0e9d0e364508885071924b6592892c930739f4749496f95662ae460449498f0a06b2427cb250fa119d65db86748feb39741a784328b4702742d1471d8e3a0d622d1c0a50b450fee1fd87f4905720ac427439d97e60e74248844d123e05a205ec0bd129125765db89ac92a7181c5298134822b0ae408a87448bef119c2fb43a3874625722f4c5e912a515fe58185890afd0d6e1ad896e915b2c7457c88ac92fb1bc43a7443188623e924bdcb65170617c2443c5ad110d009e013832e8b6326442d849538d56278c4a9484f909e077a08dc8751329043e087811b0fa925be163832e82af055c1808642929716b41e9491783761902488c9770e162fda47cc5c904e626340b548d18b5a296c42f86070d3d1a160de868491870bcc4da487f82a6206a438ca7510fd1d1e592886c8b971c5c0d185ca840f0d4c001819282a32fe43788b0310b20efc3a3403b8c6e18ec4388821104e00ec31988c317f100ee3128bf104fa14cc4388bfb1042209c0aa803b036a05440d882510e022fe431985670aca081c216487197f614b40e5850910e113de04884f6812f25dc04b48c38aca21fe5b6842c90f30bec4624871884e114a263c3c7098e2d7242ccbf90de22c0c09d4093897a195c04980cc8b3f18243038224840b1d6410241878b3e061a41ac6d9139d0eee5f989411296061c1b183ba83f707ec5fc47b7864a260c7d746b58662310c36f45ff8bfe278c5c489770d6a1eda2b0c8df0ac1208e4bb8a75122115fe2bf87448fdb09dc3f6429397e228942f082928a1f143c5fd4809901e0b24194474d815602a43c846a58c4e294c18e41ed83da38cc0cb81991c1a311471a449f8f56127a196c2f50e9907d60fa832c89bf25cc26f4249884e1a92039c07317e5088e11182488fdf31a44be4669931219a20c8c07b032119ee3d7867a84d720dc13545f58bea2fe2094c2f50251026631280988f9f26a45f847a792f62fc23b9c0ab11f11d8e2488834885b2d7465d8b5682b721240ad42c1885a0b022b4c9790ad1064e0c98fa2882b1c5c20a472d809203322ecca7511a10d462ec8350830709ec0c14709906e183a1dbc3b717ed1bd63b9816a8de705dc1a946e38dda06b236ec28d106e09a228ec51d17e519ee5db86dc8bbf1bd437185de88ab40ec839867a81970b8c2fe80ca88a32fec22a8c3b08a11b06299899a8d7721742e8426b851a09aa352c52b0a12219a0c9cfa50066064a346c3b302d617f435246898a66173228ec989208e25dc5fb899304950eee271832a80e72fdc163870900e60eea1dbc2c5076d130e4218702834f1474261419d82d206740d381ac852b06dc14a41478d82051a33aca7511b119ae41b8713026d183e38988048bf32fe43788b6d027501c60388cbf0d7517d63788b6d093901760a386db00ba066a2c2ca7517f1145e0d882770739142e58a8bf88a07388470684830f4d13de0de84f500bd046608e8119035910c64f589f3181106362188513031a11b62338f7a88b3145428b437f949e0af21bbcfaf06490dd63d7872c84670a340fe4231846208cc1ba837706fe05a2226cbf30922005c00c88c283f71bc43f74117850e0d64017811703f50ad60a382b50db61f3a21fce650da639fc307424981e214c471489251cce0924438832c884b2c0c57641f5882607d21f8ce710de50d7e52d85fd13b50d462fc820e866f294c4cf433184f206c4346432d81e214c47148925096a0d4443f8e5d08260d3c27b431b892219d2130ca61081616ca0e0c6d5092905fe454844a824710f44b7903c80570c1c015409796d6025a04cc85b0b39025e2b28b5680570a5c33b8bf901322dac5db831b150a25dc3448b57037e2d7c2fa8bfb025a0a541538b8717060704312883702b62fcc01584ab0db2048c1198235048e0cb4130817f106e18944478bf904c21aac32d866b1616025c1ea88910dda10920bfc65b089a05fc16a83f106b20cc4193805708da009c0cd432d89c60cb419383e70755060e27d818286371c8404c84ab176e070433b8977066e0d7c5c38b8317f22fec16a8625036204b441b815b0ad6245c14b87c10f86222c44886d9029608cc1ac858900ae098421289bf0cb62c2c18d435f8f922fe219bc09917f22edc4bb84ab09a61f22149c3b305250ac61738b56838319dc5f8416f8a0608a20b1c3330a9d0266295809882b72c3c3b1409997f22fcc04c815b17e206dc01584ab17f6109c39082a712ee14245b58b03087e0ac422987fd066e2024271832d064e123424483e7045e0a5c36b415b90b22edc04c8bf1106e189439088290f7504a6244835f08ad026604c842717f502660158bf302b62fe40de816f07e61af40b184ab17f60b040a3812912f2026403b8b6b1046142c036829706b21b620adc4ab17e60fcc01586bd02c62fe45fd82c1038227040ad8b6b08b21eec334445997f60ac416a8359052e1b5a0adc02b17e62fec0b182c1038212ac295872117f22c0c1f986bd042e26c40ad848716d6) (q (ReplayFast.packedGroup 6 0x30224e8c72b164a24824e7cf331e8e1c324e6cf2911f920ae3d7882a846f3a1c11b8e848043008400f83ce93970274052838a939302ac056838a9233005c00c83ce88c33ca44d041dd8f5e24620edc9f508c107660ed81d903b924be5db892e938740cc81a804b0d1e2aec31f49c19b3208f2243c4a5084e0534243481d903a0f624d8c5011f051e8e71487a292332edc438402d9ce22462013c02d004d26be7bd8986934b246c2e7443188620d4a334cb6d0cd1268679885d8932b2074141438d871a05aa48cc9191329254648c89508f3b10e428044318f3a10c22ecc5910bb126761ac86d88273216c38340f9827203e40b548538c52214a4cdc97716c1214e7108d9917e2360c34c84e510a51d86738834f0ec11f2e3e590128ea70d3c3a949959cf2260e1a7889c8dfb024437e45839e62160a42bc52f10ad25e652d80ec8ca7057c3294947890608f24a0cf3308710d6e1ad8bf287e30fc45f8491f84da310c13440a18142082208dc5ad02361c1a488c6250769243e17d89a491e340cc55d9034890f124424343cf879e2fca473c46911961532471c483131611e22ecc9870bb2232e4658f46906b0d641048609106912ae0aa827704dd01ae18384ab00d5221e146883104c9098e14e885b04c501460b3805090a7120c48c40f181e2249446e88530969215e14f8262903b0bec17f8b250e2e2fe420c47e992a20d3c44e47cb864a081c7d646cb8772009436542878332140c1d38e0d1b32360c14382b68f4724940d081848edb11e40d084ee829305244ce445197f6128c228437b8bfa0dea390cbf716fe12f223dc47b03451c6e29886d28dc314240db876c8d6f12d423c467d9ce20d3c73c820c8c6b18ec4434185830a249446e8853131518a628185de881b14f420641d389d214c429f86d303a5062e281818a8bb33d8c47145cf9ec623c22a6cf630a9916a67b088f08a931fa42a445918fd23d322c2c7cb0a91160e3e58f4c8aff3a4448741ed83da39a22b7c1ed1cd5002e0f6800a832f065c7344531832e39aa274c197001510ee21d84e889df10ec27744e78876399a078c0f109cd0e9e0788530830b061427343a387420e8a196c32d17e50e361c6814a80ef01dc2bf42938e360e9a111c635052507d611181f48a830bcc2c144db923e2fca26bc9891221064603c8190860325e426d40318602059c01843ed930a0fb2040ca7f010104a60948bf28237039c08d44d58d66035a263cbb70bb1103629f840c88b30e1436a444f84fa1ada21bc19f1e51074e49581d2881b131c0e941af85f60eb20cfc19f032e14c40c28d9903da38840cc8e0d029206bc29b8bb70c8d06be0f681970a6203c46c28e21033206146cc8e0d13420a7c13e840d03da38840cb8531030a36640cc8e0d053e03c46c281bf013206bc38b8bf90b0a113a206c81d056e1c4c31283a701320d1447787c31335067e005840d1cba135472e819f103e3a6c2a384370cee116226ac4d5103e151c74d86cd1cd6135a206ce690a7e207c2a38e9b081a10fa1a2c8e5068910362a0840d0d9915066c280f10a62177c33b82e917f1140e0c2853089af15041748bf888b314cc2a08e6b08b6399c22c85330e26215c31782790f4a0d9424a850302ce03c46c287990b5a1894075825310f229845fb89931712265435685ce88b31e64075887914c2264c0768b25114a0f3221bc19f103e3a6c1748bf888271b6c2c342e9976e29d42b6419f84f2397422c81b105d215045db87a3106216443148d8501e206c429889af0bbe38342b7819f08262fda174c67d0b5210dc198871705d214bc19842e98dc20adc70689af01e2361439087a911ca1f1429b815902ba2fdc048808904a21b6c5c482e909ad1c8618b83450e422c0c5fc45a9836209e46cc81850a6226bc2ef8e0d052e052413643458b520d12390c1c30a6e107a370c5df164a06642988e0d01e23614220885f11a61cf4185831706dd19f60d886b51b32061429888bb0bbd18a65db88310f46164439086e10c5226c422245418cee177c2a085311c1a19f40c246cd9ce20d3c4c14541935e03c433d8d848a1b1c0c5fc44d59ce2002c1a78540894f182435986a488b3002c735853e882718dc3198412886f0a6415544138e2614bc4a381c313621b321f8c27d0f4d097e209825e81130e2404440eb87e60bec1ed40bd817a03aa12fc25f07e10f7e1ef84d507b510be17d8282839310dc217903c813f116419140838106027c1c481c9094d07de28681f6842f0b2410b48938092011c3a240bd817a2502386c70d12350796009800d04a207923b6c4f509d714ac21384ea8a03246c47388cb0a01160e1f9876c89af224c1db43ed8f7e135a144c38916d62fda0d3c4fb05120fb40d3448785f614ac24341878b06061a1d3c7c110b60e9a436c5330c810e3e048838e8ef321b464a8778937f0a344188268936b084429a821c93631bec15949ad960606b220dc41b181126a60a48646934320dc7068149133905b6540816c919b0a74466499f86de26820b6c1c3150605b23adc5ad0eb5132e1f982f30995266e5408444856f052415b492f94ea107a3bec5330ca11ade0aa83408bbf388424185de898f10fc49543c78d6e12fa174c3c7098e0ba42f8411d823a04343be488984ee24ba379c6db111103be09c80ef03450d7e4f1835e8cab) (ReplayFast.packedGroup 6 0x10fc495855d1e7a39947108483082a2fcc79482ff11be239406f88b712ee191419c8f8f1c1a103c23381b1096a1fa414c87cb04d2153c138827b05be101c07087691f0a175c7cb87d30dd6090c0c6408f84622fe4592808f0a6e29d4071408f9c42360c6cc8bf10d3213947dc823117f229d40198b25208e0e9c72e81970ade3a6c206843f1256157479e8e65090610545f980e30fd20bfc46f888d07d602fc4cc87cb06720e647c7841b1f46153c738840703620d3c3b4808f0bae38343e9892504863e1422ccf9704c50b7e16f865c84632fec124803317e210d41188bf100662fcc5fc8b6b12ee158438b8b2505f614cc12581e50e2a0e1422e86d5114e213c063810307ed096680a812284632fcc17d83eb08b205d45fc40e19cba12d43b08f3d11fa03847a9823104b110c6312885b086114f6297898088f340fc20444318bfa1aac3ad44238d3207ca091d01f0abe409c820823b043a048c10144079e7a39744e784830ec10dde241847886531f4c37581da84c71bac80481dba026149c24c84650a7900ce0198bf9176e29d45928bf116060b6447288df05ce02620ddc35308621bb44d641af8a5e2c94446841483573cf47a381aa806700cc5fc8175964a29d44708bb500e72c0c16c4033806614cc5fc8537164a29d4071403791ee00da019cbf117f22fcc0198073164a16b452d81b1035e0bfc343875f114605d43978771019506be0198bf317ee06c4047417584ee0d02047c3eb03ca0f641c2888880e72fdc0d780df0a6e2c9453a827717ee0fac0d8808911361cbc0a9814f0eb2107c23b876304a20b1403983290af605d404740e396061c5c57940df81c6187c17c85b71112108c1c480df088d038e1f583db03ca0f641c2888903761d640dc860101c60c7a0d7c3eb05f614cc0aa81af04960c7c1c280e30c8624d2019cf7b1e7a39746c1856f1cca3a6c7108e0d096a120c3f48bf303b636645f8869904be273c7c18263164a2fe4581871714ea2bcc29b8f29208e0e9c0cb843f125611847dc83bd1ce20d3c492851109d21f4c7108483124a0e9c0cb856f081a10fc495855d06663e3c22d850704860ddc01990150a4e101a20dcb250bf624e20edcf3d1cba360c2b78e651d36388470684b509061fa41318f291e623d1c5928bf916061c5c53a8af30a6e105417f90471ef60e9c0cb843f125611845f98bf707d610342ae833317e20f644c981b105321b7413488c90d86076c7c1891b0e1a3d543b0892312f1076e5fb8f8f06a6175c22d8fb90fa6090c13d827107d60f6c207864513023e5c375818d97f6407c1f0870e80673cf4289818d1f463e9401981da84c72fdc5fc8bf307d60bec22c81b113d22fc42d6853305f62fdc1f589e704960f6c0f2838514c21b54165826305c617f430189930b5a2c9453a871706de2b942e888c90e8e0624166858b02d6040c45186c508ba250c5c18b67083527a65fb8bf30e2a2fc2492cf2903e51c561f582fb08b206c4299824b07b607941c28a610daa098c18c85fd0c061dfa22cc1b10a6623d4044845907b1126680f855e880f407c24c43ad880e0eb22d5c23b20762492186c5ab0619070e38987c10f86328c41084450e2a070a0cac2770329279e17d89588a0b1bac1bb80330a0a141a4f2c45b1ef622542a38f830bae246c48c819293b73ee42a344558fa6115244acf8f08b63e5c27485468adf0e9c2ef445591821bac22a45298ade1b4a22ad03f2026409c204c52108a90b3e5c482cf112907de204852903ed1cc64cc87ca8e3f1afc15041cd8e3e1cc413c81cc8e632fe43988b6d13b629d421649db8a6e1c7c14b81b4937329d42124925887a080c4da453fa08e14fa353c8f310060e2a315c62b0d4d00265c380088fcb0b245fc86f116da26e238fc71f18822fe4581815f02c229d420f853712011c3e439853e8a3329d443887e5084905b618b816c8933157c28c41c9975212620d4c1c90351035606980d50e1d07560ea816a8a37411c28d459b8fc60efc2cd4845a07e10f233ccbf914ee19e22cdc6390b35031606285ca8933288c422849891bb277c18a47698ed2232a3e5c8e70ed11e6e38b892c8e631c7c3424465a03e2fec81f9041206640d430c902708ca1f2a38fc79b17f11bf62a8896d0a8d06867cb89cb0cfd062e0c281a1031514fe2af853e8a7b08fc29e4669840608422aecf290b09154e45280ec8a8f15543e9855b118214fe11f903f0a7b084428d82028a2b145481e423984721572293c23920591486398855c89d33e747d9445b9f36154a192cf9b1f650c8e274853e8017002c29f42ed8a7a14fa11fd0730a4108ee8398526840741cc11f41a9840607b40cc8e29096a2374732845b125622dc4c38f9b1f621f4c398902b1cf222747988f4712363e0c7cb8fad064a404c8139041087a0c8c005853f0a8e1614199854f0aaa157c1a181a905da427a0d4c1a90a6e08ea300c00d0c0101ee009870080ef01ec03b462d8f5219a2247c6fd17ed0c36316871e80a30c34028443b89ce10ea0d3c48f034d06464728190817f14dc05f44e781e2139a45ccb251171062e0c589248fe31fcc3f8858c93b30ccc2a849d79396246a3cdc67705d110c61a9879b0861074609681d08e73272c0c9471f8e3e1ce24e1c04b11e207544e1470380921c0a465c5a91196173a4e9c04b11e2))))) (q (q (q (ReplayFast.packedGroup 6 0x272c1e7899d02ee21ba1f6ce5d07da1c32117c25107d60f8a10aca5b131e154a105c64702ba25fa0ffc20b042a07fa0b7c22f02de1f3221dc3070a660ce2211c537176a276a203c98917120cda1f6c4830ec10f2e72e8e0d08760d3c44e437792321ce2180c19113ae279215bc277056d0b96296865085a314dc3234271832e0c8a0e1c307035f102c19c41ab8362022436a88f4835317f418e41919196063622d8547112a17dc2eb4123880a0f6a052ce21014903866c180e117e102866c18bf11b32108a02dc2990362007400f805b18760282083cbb703860262070cd990d32152a06fc34f041902fe3fe816a814b383424186b6806f273c7c14033806629d45fc403397e200dc05f819100662fe4052856105cd029605f80a7014a00dc5f8859500662fe45b58037176e266c05f8bf10cd61694052872b164a038401b8bf917e202fc426885d00662dac5db899b0cd61cac5c187a5125e2be457f86d1088628cc36480de81c302e42ea877b0f2e1e543d2892f15fe1aec24b8783057d037e4ad8a49096d02fe01b8b2517e202fc312885b018e2fe453a8bf1006600dc5db872b16d602fc59288750b5a216c31286cf133620f45fd80df125e2be442d86250b5a1aec2da8b830cb5037e5b58bb714ea2fc43128977085a148c12487fc817f00dc5db8bf100662fe406f8037102e00dc5fc82e9006e2fe45f8803317f61e9405f40df81be1f0c3e0812281bf2fcc5db872b14ea11dc5b58b2513360a644bb8561009e10b437f853d01be1e943f6892102a6053c4728281118e1a2c040844509421fdc1b540df976e20dc581859d1192128434582d10c92040205fcb6b176e29d44cd885d0e5620dc174815b12ee2064464856b04921a2c3fe8b83146605ac1848301135a1b9c091408f964a1c5c3bc4037806e00cc5f883ed031900de05f8bf101be14dc45e808f0e5e2b8c3938899053a00da047c0bf011e037c29b81b1164a1e2439a85b6817f023c5f881b101be14dc5fc8b250f12163c38b87350dba1b1a047c08f1ef239740d48e211b062fc406f80e10a6e00cc45e86991b32139474d834f1ce215bc7328e79113a0ddc45f8f3303560e9c0cb843f12562fe4206855d066629d47bc8f830a6e11845da8fb9164a411c20a834511be119c2a8896d0fa6090c05f8977169e2d04437810702960fdc0d7423182d617f43b882e2835f17842d841a9811e037c5fc8bf100662c0c38b81a9011e3de472e8d830ade39947388e791d360d3c44e8bf100662fe47108e0d096a03842038f83074e065c21f892b08c206c406f8bb51f7214dc823840d0aba0ccc14c89770dba23241aa855112da1f4c121886f168202fa0d4c1a9035d038606f853501c2055413b834081c32fc40198bf901be038438b858f0b5a1e2435684b912b6257c09b884110920afc4bb8bad068a15844d684430dce185c2c640e18e2e2fc4019808f17f2037c07081af0dda1e144d641af94b62dac4bb87fd0b5a09cc345868d02d6195c31086230c9219342fe888b0aca1b1c17183f710de1d4459f82e483531bb44a440e181be03840d481af053a1c5c3a341af8a6a0c7c3978ad70ef106a6047803317e22fe45b58bf305f625dc3fe80e11712037c29a81a90ede17fc53085c103461bb40d7829d0e2e18ba0d7c31f0e5e26b20d4cb6b12ee1ff45c487730d16068c38b86ed0df218bc0d6886110a22c3c58584430b1a24243ef84b081c300cc5f88bf917e60bec4bb808f1ef2360c1d38e5d032e15bc21f8e9b125639947108e0d096a120c3f4846101be14d45b5840d0aba0ccc79e876103620a641cb88f5139e102448f86dd0e5e3e0c138827b026e03845da80de81c33ee43228f8f08ce116c7cb85d70dd609041218bfb05520f840d485130a0e2324345876f1e5203820d4c23917e60bec4bb8b6b202a149c81f81a9118e0a0411d89b504061a4c21e41a991921a2a06fcbf914ea2fe406f854500662dac4bb8b8916c21efc091ca7506de2c0c40340df97f2037c5928a7501c5037e06f81b10a66065206fcbf908b2023c7bc8f3d17e200cc5fc8bf3069e3a6c72e8d830ade39947388e79113a388470684b509061d844e78f8317f60e9c0cb843f125611845b5840d0aba0ccc0d782310b5a25dc3fe8a5b01be0a7417185fd03461c5c46940df811e3de479e8bf100662fe45f9834f1d3639746c1856f1cca39c473c889d1c42383425a84830ec2273c7c183a7032e103421f892b0aba0ccc2308bfb035e08c434c8d99124a14447dc84670dd613a43e9901f10e615441218a5b0b5a056c0d8900920263e3c283851302461424592871700120f2c0c48f2901be06a222ccb25083729d4071440f80061a32204c53302ce0c7a118cfb905f614cc0d88b6b05320e5c154897711ea191448f86dd0e5e059c138827b026e0f842338f8f0aa225b47cb87d30dd6090c80f8873207e402480990270812232414088c70d1506be0ba8bf8813f027c4da418d964a11041b7885f0bfe18c2047c03317e208c45fc808f176a23845278561125a18ac057408f811e2fea0c0d0130a4e126411f82110d2a080a06fcb6b1ea63d541bc834711e6258415f896f021627840c040bf88ce3e3c22c408f811e08c45fc8a75164a02fc29b80e2817f08c45fc8a75035e3ee40198b6b164a411c6c183a71cba065c2b78e9b081a) (ReplayFast.packedGroup 6 0x2204431825d0db108e60508bf71ef63a6c0588d83074e36645f8869903161c6c49581d30602383411585fb0a920ccc0b683051ef63a6c0588d83074e36645f8869903161c6c49581d30602383411585fb0a920ccc5fb80a117e62ed40b6853705e607947c78bfb04961b5480480a1176a3ee474d8d83074e36645f8869903161c6c49581d31c1a08ac2fd85490666120c72e87611e661764258855515ae1c5c5d68ba50a6e407c52d85ad1e520fb47c184e51f2e1f4c11c87890e6a0c7a182d00903b7411c7bd8e9b1b060e9c6cc8bf10d32062c38d892b03a6383411585fb0a920ccc2418e5d0ec23ccc2ec84b10b221c5c7c780a1176a3ee45d68ba50a6e407c2aa8f2907da10e47c1827b1f2e076c00181bb0dd508e6460846503761bac8099027047240cc81a8619157a1a320b6c71716063e3c5da8bf307d60bcc7dc8cc1175a2e9429b901f17e21f9442186f10986232409b874b1e52138c3d883530f0e1e2c4d0832f0a9e175c1b08907060a1f9417983eb065e0d8448386f116da2c0c80f816d08de165c80485f90a1e1d9446d854705ee114428e89b6860b411c8048422860302845da8f8f1ef63a6c0588d83074e36645f8869903161c6c49581d31f7239c429b901f20120c040508bf717e614dc5da87e506090c0672e81b1069e05242fb8e6501c2411c73c857f117e1524799833314b616b42c885d91e5212c421c830104f640cc81a8619002e13fc24d430587d60bcc485833d067102c60588bf8856b1b7409b40b181622dac5c489770be21efc3de8bf1048315842ba40b197ee028429b8bf307d602c45da894e81632fc41de40ab91560ad2050c0b1014200cc5fc8a75160602ac0d88533018102ae38b841e814302ac5fc8b6b12ee29d405082410532102c0d88bf305e62fc429987a5072e247c2048717045e1dbc14687fd160626f2120cb030e2e107a050cbf914ea2c0c0508717083d028605580b117f225dc0d885430a66030471084671d36360c1d38e5d032e1b34495834f1ce236645f886990316399473c889d060a383427788bf1e661644138822d0a92239c7c7854f0906407c8048f290f3a232c2eb821901423e147cb824106b5088e5f887fd0e2e28943b981a3135a1bb4373822309bd0d6e4608b0302b625dc3e48b8714ea119c0ba8a5b0b5a201c7dc892912661bac1bd9013204e185c23c430597f206c40ca8a7516061c5c20f40b181622fe20f7c687114a07ba157c809097902c605580b112ee15ac3da8bf112ee1bc41578b030d02096642185b2816302ac4bb856b055e1ed43e48b871706096418280b0816b28cc34540b194ea2fc40ad88430de22c0c0718681163a02d405888ec84b302ac4bb8bf10ad60abc3da8258860b02ac4bb856b037e065212cc6f116061bdc34041f1957a103a055c0ab17f107be18b84ec815702ac53a8b030e2e107a0d5c2990a662fdc1f581ab03620e1413481ef03e20eda055c0ab17e62fdc2998bfb04b21df4019824b035509665f982fb0a660fac5f888710f4a21a438c84750fca1ec4261424b858a0c120b6c2f307d60d6c3788b0317f611bc2cb88590eca236c0b9893b0c29055e4c9824a81573dec74d8d83074e36645f88699031614c40b68e5d087e24ac2068e65077a39c473c834f113a15241998b250b5a2fe453a8f8f14b62fdc80f8bfb17e62c0c0ba80e309061c5c4038fb91e52268479884b10156388401980e102ae24a445f8e0d0f3a02847c189570a0e13a4272899710e6090c12c85131f463e944fa89ef034626b437683530766163a055ce9b1b0636645f88699031639747328e711cf20d3c44e8f31074e14c421f892b134214cc0d88bf9203e052413585111c1a04dc402900907da1a341a985551f0602ac2eb8f970d1e1152125c98904950b663ab88a50d0e22e4179896682af055424882fb0a6619cc215843b02ae094a0b6cbf1062e05b416c8bf888f70b242b142d9964a21c458187b306de0b6218dc7870f1611ea0c5c18b0add050659287170a8a0dbc20c40ef8f1625dc3788b710bda15c430d85f1174a2eb4077814108410bd617a831a8c2f1a3c4e186018f12163e2c784b882af0d2c0ab45fb890600b22fbc1b1032917863c4858f12f9174679e87308b83404c2d545b38e461e822b8ca7512ee15c22d8c65b149a12da0c3c187029506063e98243201206022d5d027047308e42d545a5976a21c2277cd8317e2366434c84ee8a7b116c29e854708ce175a07ac0f50df61bd22bdc533067106367c785a9031909ee7bd8f8f060240cc81a8619124e1a0c0b9857a82df09ec0b74305870a0c121bbcf972012154c0ed88fd06ee1baa0edc4e51f2e076a0cac533032916762738e788a7b22dc7bd8f31134214f22c5cf9704c515ee1c5820712363e0c2eb8f970fa6090c131456590861bc412e41db8fa6076a2a9d00917f23e142728f970fa6076c236c6eb08da13a229ecf4706010ca67cb83288a4f2fdc22185268a6b272c1a944ff813a02ac11844ed8dee052a275c4ed09fe13aa293c9030975144631280c089d314443db44e592ca13a2258cf8f08b5122e1eb894d0915126613b88b0891709dc245449797e21a646cc8d831cca062c429447794a616ca22cc39107261b6c42b40bd94c2102c05e43ed869e39c472e8d8317e2366411584ef12e20fb21e7c9770042)) (q (ReplayFast.packedGroup 6 0x24644918834830302845da8fb9201215540318f3d0a6e3e3c1bb40e18e2e2c0c135851111921b0c34640c197f2018c050818d1ef63a6c6c183a71b322fc434c818b0306074c031871b12561574199834f1ce2052470684e71cf2227423084b1045602845da8fb91e7a14dc80f8bf32012038472e876d117e273c7c184e5030202840d88537018106068238895030240cc81a861909d21a0c1a388fd1e5106365f88b0300661c5c08c8b6d0de20c5c2d68b25198206c452d853710b217d408e818d00661bc42d68b250e2e2fc466081b114b62b943af819503de032c4d687510565063620a836f056605ac11885fd135a1d44171411990861782070cf7b1d36360c1d38d9917e21a640c5818303a6018c38d892b0aba0ccc1a78e71029238342738e79113a118425880a1176a3ee480485551e7a26645818cc1036214dc80f88430de22db442c85f51e523cc47a38119208e3e3c13d853d0032246430c82071236038208cca5b15ce16b428880c302321a320c1c3bd17e105b65f88b6b12ee0d142b082de81c3175c7c1832881632fdc2f681d70d8609fa031c06317f1016e00b805a80c7028429b8bf317e22ed41798063129e0f5c0d7829907fe264c5fb8b6b0ffa1dcc0f880a10a6e22f4031c16d08ce3a6c0588d83074e36645f8869903161c6c49580e11c1a08ac2fd8483037639743b08f330b22074c2a488e700c63de42ec855101422ed47dc853720120e5c2aa8f8312da1f4c0c180a1176a3ee40b684671d3602c46c183a71b322fc434c818b0e3624ac0708e0d045617ec24181bb1cba1d84799859103a6152447380631ef217642a890090aaa407c1cb8f8312da1f4c460855f069e06c429b818d1ce2144471081db12ae1bac23290130476409c1088203087a14542898f8f0a0d060e82382631f1e3e5a031ce9b0162360c1d38d9917e21a640c5871b12560384706822b0bf6120c0dd8e5d0ec23ccc2c881d30a92239c1a781b102da119c5f980a10a6e2ed40c6812305e63ee4738901f17f60fac0f2883b11863e3c8048397070a153c2aa88cb0de6175c71087d31182076c2a98957208e1bac23286d50306404c03183e10b55076e6c181f31e5106ee5f880e10e2e2c0c0b68b6b031a322c3118bf301422ed41798cc1175a2e9429b810f0de2210c26183eb06721f943ee87670e9619e4271832f14c21e1c3c5831b11020d8c25b82be81c305b42338e9b0162360c1d38d9917e21a640c5871b1256074c0508bb51f7239c429b81bb1ef2076c72e81b1069e05240ca849701c2411c73c857f117e15242308f33066615447c785d70fa6090c1318f971f061e74794412385e60f9c09141db814205b40dd8bf10a6e2e945d68bf305e60634311862102f725dc5b587fd16061c5c42181b102f6222c44b86570c920c6c4be417b90861bc438b8b030bda25dc5b587fd0bba09dc132817d02f60abc18d888504e506ee0c68bf301422ed4179853707d6079441d83850eb209dc1a0410f960625dc5b587fd0bda210c378871709861d2c0618649112e15f44458863021d05b674d80b11b060e9c6cc8bf10d32062c38d892b03a606345f980a1176a0bcc7dc8e7108d614dc5fb8f7b07d6079419c883b11863e3c202838502da02845da8bf717e60bcc0c683eb10760e1429b81e50eb209dc1a0416d9c1a08ac24185fb0a920ccc0b68e5d03620d3c3b086f31e6638842ec80070962246c7c184e51f2e1f4c121900903621c5c5fb80a1176a3ee45d68ba50a6e407c5fd8bf317e2076c46086d5030611941658063026e0f840dd83a8831b028429b8bb517e60bcc0c681af17e2253c1ff83d713262fdc5b587730ffa0a640f880a10a6e22f40c641f18e2e068c4d686ed0d1606c415a4191895e134a0c6d009203e02845da8fb917e63e3c11c84671d3602c46c183a71b322fc434c818b0e3624ac0c88e0d045617ec66081f1090639743b08f330b2211ac1cb85a90bae1f4c46083051c42074c2a488e70a9e15541a78bad174a39c429b804b1e52063481f81f3208e255c1d4c6eb0b810e5e3ce8f28860b2fcc0508bb51d3602c46c183a71b322fc434c818b0e3624ac0c88e0d045617ec660823903e2120c72e87611e6616440e9854911ce06c48048fb9175a2e942358537203e012c0c680c1208d07c638b8b0316d62fc412c88430de217d42fc83050cf21d943a588630bd2200c077404b8b5a296c81990350c3207c42d68a5b206640d4478804b0c32241c55e83b510aa110c4e98a3312b616c21adc42905e9064638b823916d625dc2338e9b0162360c1d38d9917e21a640c5871b1256074c0508bb51f722eb45d28e710a6e407c80481911ef21ff4794858506660d6c0c88bf10142330411c897716d61ff438b8b030a6e210c2fa81b1111e05245928a5b0b5a0474118435b9cba06c41a78149032a399407090471cf215fc45f8f3113421e747c186fd0c32270c1ad4191a0121c5c11c8e9b0162360c1d38d9917e21a640c5871b1256074c0508bb51f7233045d68ba51ce214dc80f8f8f060a39741a781490bee399407090471cf215fc45f85491e6616444738f290f3a064481990350c32270c55e835b964a296c2d684190d1a24a4300430596062dac5f8831710861bc42fc888f0cf21d9c1d484c102d616242ee430196060a5c5b585ed04b2210c37881b10cf2) (q (ReplayFast.packedGroup 6 0x2fcc53a8b2502ea260417f841480c714bc013405d96c62e0c5b0405b96460c0a029c837026e183c345403197f2009c02981bd00622fdc5f8805b011e2c94297805d12ee17fc5b580be80bb1c5c37687430f0a0a742db89ac80b7014c01381bd17e22fdc15b8031053e14bc36e831f02c2016c5f98459088e29844bb8b8911921fea02dcbb500a60a7c013852f063e05841728b03083e29d2029c03117ee014c5fc4057884e0bd2029c97714ea2dac5db84b2809f27745248a3312d500c6013852f17e22fec5fb8031004e072c02788bd17f20a64134828d11920b6c38c813717e625dc5b581750d160ffc4a7803303a211640ac82fd118d013e013852f00622fc45fd8bf7004e072c45e87170a1217b414c897704d207841fa8775025e18245fc856104b21384431810f041e052a018c0270a5e009c5fd8bf90062109c174403180622fec5fb80270a122fe45f8804f036e04b414a82a50dae08d45fd82e905522fcc17d86450756194a018c02703962fc40188bf70066014c3d587ad06de0c3445a856117f1014e0298bf100622fdc39580330bda20cc0138bfb0a122fe433588c916fe158412c86f104ba1ca4097887d0942052c12d8351017d014e5fc87a517ee00c42b0803316fe1cac5f88833004e2fec284805312ee2edc4978a751046274457f8af90532239424f814b094216f441489c7109a04fc1b54053806200cc3d7404597ee2c0c5bf80b080632fe4018840b17e60bcc5f88837004e2fdc33582eb11922fdc01acb6b12ee1a2a018c02717e600c401a8bc105e6072c245403597f22fcc179802700621cac0db87a5091624b2018c52f004f016c5db8bf9004e2fdc02d897714ea15ac3e087c3160600fa013cbf900b60ba403180a100ae02245fd82a917e2016c01a80330e260a5c41b812d17e60bec1f58bf90a66057c02281b10b0e055c53a806b02be04b425280530062066c214878d004e100c02e406b960605d440383ad07b2237c472816f05ce233c4ce82c706e50176162811080af2fc402d80a100c600d40198713052e20dc5fd812d17f22fcc312885b14b616b404c85b505c21abc0df80450d621824110815714ea143c2e984cd16c62d9c6048309163e2c2c0d6860f1532244409e84c8808b05342998882807f0dbc403403597f214cc01a81c302e900d60508bf1006a3e3c02d80990f860a4c34c80631b060e9c72e81970d9a015c2b78e650cfa09c41168e711cf20d3c052893f0a92120c5fc866b1c1a388480f8d9908663ccc2c888e7007e064c483854f008a2fe45f8805b006a19ac04c87c30526216c312883714ea232405140459f7240242aa8f290f3a232c2eb87d3118211e481390130dd63e5c7c182411ef500fe01a8bf117e6016c0ab8099037e216c3128713106e2fec1f58bf9002e006402280990f860a4c42d86250e2620dc335803f0c1e1e1428586c709c60482022c05d087610ac0b2812b14c2098458182b9080629d400480770f0e1e2c0d18655027622845b38b37028500fe53a80a2806b011403581bf17e6018c5fd853309560a6c147851704ee14cc0d3849105f60fac26d839d006a020c27c835b06ba00fa035c05b01322fc201fc03f0e6501165f9849105f6011202ec53300a2094a02bc0a117f2016c5fd805717e21c4c14b8837025a2fcc04c815f037e14cc24c858702ae2c0c335860f00ba294c05e816b08610176299812d054e128c12582fb03ca048c0b7805d091210ac035405d84a602ac02e40bd800a08244ce86090269028e3f184770dee0e3202bc0570036006400b8bf10e260a5c09682a709462fcc17d809902be06fc299858700a22c0c0cd81a5033a05bc15c8405098a08ba050cbf900b62fcc0ab807080c72fe40ee805b97f62fcc6c183a71d36028429b80631e7a03040518e5d17f200cc0cb829f017a411c5da82d11f7226a40ac815d1f1e3834078840d087e3994495855d01d2119c0d8805b0182018c05180bd17f203a45b589770cba1efc0a0405b9ce2016c1a78e79113a17442a780ef1ef211842eb87d30486098c7cb8f831e523cc47a3891b12320f3a09fca33057d03be4bf808905f903a605180630066028429b80c117e60b440ae8159176a2fdc4bf808905f902f63be8032814704fc5fc86f117e2210c06080a117e633045da8b251192096458180a316962cfc3da87b310c60dbc34088a5082a2fdc05e82fb0af5028e5f88bf9027e3ca40318f3d1d36360c70680f1074e02840a8871b125622dc2988323103e15745d28b03198217e442188c90e2e04dc0b58bad0de206b43c5878705ee179c1a984c309c62db424e875505922ed47dc8b2509064024060853717f62fcc20e825d0362051435380e90eea0c242348f8f014629242a782bb0aaa03bc14c831f17f22fcc5f8830102b22fdc17e820a81df388425a802d1e623d1c48d88cb0bae1f4c0b680ef02f20fac2cc8923064e10520b6cf7b03563e0c823858a82a32fe43788b6d10861ea43fc8bf916da33043dc898f1322054209fc0c1014214dc45e40c197f23a6c6c18d9917e21a640c583a7018205b438d892b00c63cf479488b71606028466081d30aba39c45b58977069e06c452d853717f6063414b812d02920c047068e5d079608ac3b685d11e6222fc7a383ed0b9e12c459285ad027e0384823841503023e1447e8f550042) (ReplayFast.packedGroup 6 0x30c0b988db0249061e5da85188307118c092cbfb0c2a114409287da8303270c0d4868e811b249c483808d0f121d2413c808e82f7210c32582c281333cf43bb809911fa3ca20bccb0b0f161d22086c1a302d604340f1416f90be1fcc166416d8c0e2e242ed415d9c1a238a043c2f1008e09f41fe814f02a61d641278087039e129c06b415b8f12212a0acc12f109d047e738811f1305055e14e89be82473a6c3c8812282a308dc44e41119ce2044408f414b8bc60aba0a1cf791342187409fcf7917ee175c19281a106a902a64c580a8827b0ae4161413b94aa1c92096c85f0c5d048e35a89c0823f18a47108e0d0906262c48641118d6a3662085c7b513222d62083c27702aa099204fcf3d1332027a074c36f06ad038630880e0816b157c05a40e1a076211410140c1a0121842025cf79006e3e5c02540b581d2048c10882030222402428a400b83da002a054c9511305028e2eb84e508ce04fa025cf790095027e79e80a31e521872019c5550065020e35581a8809f25044d8404b809e02a402540379e7a00da027cf7917ee1bac4d1804b9e7a1412022c0bf0dd608443088121040500ce2eb855b0fa602fc46080ef0cd100c65fb8b7f0ffa00c2015cb7f17f1009e02780270a5600ac5fd8027009e109c284886680631c5c5fb88430de205342618045135a17f435585e9147a28cc324811f0f16133c0a8831c80572fdc5fc8b6b020e25dc0158bb5044500ae013804f17ee14ac085810717e225dc5fc8b6b0ffa00cc0158e2100123ee409e87170b5a2c942b0803103123e3c31283f71d361b9c04189ad0c32274c3c480b48063009c027852b020e2fc45fb897717f22dac3fe803100123ee409e81b70b5a296c1a28561009603840968f8f1c423a6c041402b8056057c19f4083a03e3de45f9804f004e14ac083810b02762fc45fb897717f22dac3fe803308d600c46cc8d830d3239c4706859d074e062c29886d3069e08341098e5d010624fc24184330182261c23385d70fa6001c33f8f970dd621cc191822d0a922764121855b2012076c308809e825b20dc4774033804e06dc5fc804f00622fc401985ad14b60382085cbf1020e2fdc4bb814517f1041e013804f0a562fec2138bf3090e041c5f8804f0cf617da083c2f5006502be42d88b50aed013e0278bf880f30a7442d85b6809f055c592803114b616b40838bfb004e04ec2848bf10cf60c5c5b681cb0a5e013c0a480af02862fdc2f689770ac21ff40a5814317ee1584013897717e2041c2f68317009e02bc53a8009164a16b437785dd00f2188c4728793088a0c2c5d28b4f025a2be41e8810b10aa079c221866d06d9052e0b5815b053a0a5c17185a307f2175430487b30dd2250c11389c504ba19341b6414380622fc40838317009e02bc2d68a5b02ae19ec09d8027039614bc0a48b2517f6052c171860902b2160417f8bf1020e0c5c0278a75004e2fcc29785ad028625620adc67b039616da0acc1cb052e26ca057c727133e02ba0a5c02717e2041c33d852f02ae072c14e85b6829302a427f4143964a2ed4470837f0ead013e013803117e2041c33d852f03962db4004831702ae2c9452d8bfb0a12050c5fb85ed12ee158421a87fd015e052c0ac862302920fdc2ee88630b6e1ba4270881502d60a7409780bb0f2e1e54027859f04ba211c326852682b300c45f88107062e050c5fb8561015e2db401389770ffa072c52d85ad17f614240ac8bf1020e0c5c0a18bf70ac202bc59285dd11ca15e418541598d1a148c1d9829d063a1004270836f030d050e53a8bf1020e0c5c0ab8bf307d6050c5da88e105b211ec3ab41578e2e2c0c5928107004e2fcc5f88a7502ea0c2c07182ff0a5e2d344ac814482a3297c604414d96061c5c435414b97e2041c0a1802717ee25dc0a285ed0cf614bc5b68009062e2fcc1798773029628f4311817a8297009c5fb897717e60bcc0188bf10bfa1aac4f1831d101e29841ef414596da1ff45fb800916061c5c42186f1027a04643a5880501e201143c3878b076617f426784208287009c2978bf305e62562083c0270a5e2fc40838bf914ea2fc401381b7164a050c0a28bf712ee2dac3fe814b029200cc0a88b41029905465fc8a75164a038a0a6cb2514ea1c5c20a893306be068c39a85b68297009c4bb8bf90ac22c940188a5b0b5a29d409d81b717f62fc45818717068a038c20a8b41169e053401982971366182417183a50ed621940a5414d8b5a24a4499835f034603c4356858e828b2fe40138bf312b20bfc20a4143976a1e6a09fcf7b0cfd04b65fb8b7f17e217b409d802703962fec0968509052e08a45a7856482672c942d681330ebd03c60d186e302d5027e81d8507108a144c078809e827b2e940ad413b97e200c41de4135a076044206fc95101bd001e0fa825f1e66001a03dc4ad053607da006c00d00f504ae31485030f45048e820823a8243410428d4111a08210f2087d03f047503c681f834281df40fc28d40e9a02a409a060cf330b2102fe823823e817b11a422d40b18a9a116a055c33308b50296234854e814715342a740a18a023e1204cc91b1f09023e3968bf081130fcc40e40578a5a015a041c76d0a95016e5d8805a8013297c0044077960e0722035c22d0ab9018e495840d0ab900c6013803100c62fec1c386e080c72fe40318031004e)))) (q (q (ReplayFast.packedGroup 6 0x1f8403984490e562c9401f89150d0e00ec31b89ab0c66041416e40738052003c0a78153132a2fca02dc411039a01143958029164a003c13e863508921044022872b164a2f04007815512422fe2025c4dd0fdd0116014800f03961a6c43f82810822073427e80790e2e113c59289a70c1a16b452d85810bfa0f4c2c6403f90b62352019c273138e02ea014c00f164a2fe40ee844f10361cbc5f98047005100c65fc881b0e5e2c942d6811d16061272016c163006500a65fc8a75160610640fd817d0059003e0078b0317f1003e5928717001e1e1439a81d710622402007c03f008a2fdc00787c500522fcc1f982f3099623141ed839514c2181c42f83f317ee1c5c5fc8b030de200c45bf808b04e60b4c4ea8131171a2e140b585c911f217ac1e386b904f2033c024889302f20a8a01fc045001e00fc5fb85f314a6181c42f807712e6016c38b8bf909e62c0c3788b7f030619e42cd8639078a09cc04e85a7066e0b4c58e86a9170a04c40c54045801e00a4022800f17f218b2022c9690e161ee45b68bf8807f00a4007803f0f52135c32e8b6d17f1003e014800f039a2fe402281cb007e23844b48bf70185011600782ff00522fcc1f98bf916da29d43aa82c90d7a21648048f29033e11ac80f81cd1c1a06642ef8e210a523e3c38b81dd1d3624ac2c2804b030e3ee41d783db1b3229843c8811f0b0601ec4a089a5016201147c78073031a0442022c13f0aaa2fdc7bc87d308ce013c4608f970abe011203dcd990de22c0c73881cd09063834710823d010605346c240738de22c0c38b807280972db401484d70096003e007871717f210645924073920e0464046406584ea1d7201fcbfb007e2fcc1f9842703960c1c03d838703421f9427583e30c1616bc094840509e20eac3cf403f97ee2dc45f984270a12072c183871717f2029c58186f114ea0d844dd85f50bf20b2409282c1110e05940b386d5050205ca007c029007e003c0ba8bf8801f313c183871717e60fcc075887906960cf400781c700ca115c193847500920264286403f8052032c01483070e2e0fbc01f85c7107200341c2833d0daa221c03940cb97ee032c0ba8bf881970c1c5b88bf301d60cf4053cbf307e61c5c5fc8b030de226ec1648457064e11d4443889280e71f945fc8703065d00fe0ba8bf8805b0b2448e4029805a00a401f81cb17ee073401680c317f100fe5928717024100a65fd802d0052092424a842703962fdc4bb8b71110e073438b83210b5a1d1c469827310de2d1c5a28b4117e60bec03988e511be10445668391014e1b940ce8737007e00f4382814a814f296c0cd85f902d501ce592807317f100b601680a702162fe2053c02d014e0c441878029092a07340d28916814f00b401481cd164a110405388e515ca2b7c16740a7839a1c5c2d6885f164a1f145fb853b0b02125430385ad10be14ec5c480f507a617344c9858c81330a344188266805b00b4014897701c209e41a0404b91ca237c025402d97ee00b447082ff11be23944318411014e3ee429d809917f1029e572887117f100b60168b250e2e10645fc402d964a032c05385c30c0a00b2065cbf70052073459287170b5a296c343875f114605ac2fe8279092a20bc065871f0d3d00b65f9802d05f61f942498456818b16b40b7886e813b25cc5bf892117ee09cc501827f131a17ac348402d813a0312014c02d039600a40e68b250e2e04845fb8bf9018725dc592871714ea038c58186f1168221bc3a3815701850486446841917f104463e98219118214fa016c029005a042c5fc402d805204447dc802d00522c9438b812305fe10645fc410b971229d45b6810b028100b60e68e0d0332177c7108bf3086e407c59287170b5a06245fc800917ee119c4bb8f790a523e3c7948b251e7a1c5c2418e0d14ea0ba420c80e3028a158474d88e5174a36144958863096a15744bd802d02c623cc30e81430cfe1f4c7cb82430dd621cc2af80bf0422030610180c10241048e014811117e6231429d8fb917f202660e68b250e2e16b40c4800913262fcc1f98a750832038c58186f111ca237c5d2886312f623cc04c809d014e1d1c08c80c30b960a740ec89be8133407c0e68b2514ea038c5d28b6d16060ba400488590f220cc47c78f291e7a38340cc85df1c4214a41748e9b125622dc5f984370aba0d4c05290090aaa1bc47388d99023e18744d2818d0fa623042af80bf0422080c0778121030218440bd86eb1b0a3e5c4a380988107366473884831c1a38843a6823d1b0a05ec041411182ea2fe2014cbf302ca059c0148485050605d45fc402997e600a43e281a917ed00a62428475203e06a401440e18f5e2edc2c985570fb1012e431845c80532fdc2338b71039a38340cc85df1c4214a4738843707e63e3c79e871709062fe48048a7503ba2c0c0ba875510b23a6c0888fb91e520b244958151028623ec014855d013e08643e980491182130c2e5855f1b0a0274483810f024626d402580e0835305940b3825302ea2fe20d3c87917e504ee2d6813b140a17ba0d2c215164a0f3207ac5bf01ea0854388863881eb26245c488d10b7e085442f8407025a254c07a8638832718940c941a18f3225a20cec2b90dca22cc49e419b81e603943ea41938d6604e20c6c5d70a6a028a0c5c63f03a9060e2f9893682e701fc0c141258eca) (ReplayFast.packedGroup 6 0x9c1f7838700ee14bc1f28041119a0ab2020c0051782236201ac02717ee0e1c01f8bf900ce0fbc27a8091077201bc00280770a5e20fc4b483dd05fe00d420b8245011207aa01ac38300ea19d4156403197ee06f4297803108a500160138009037a09e401a800517ee0e1c27a83ef12ea024427b82a1007e0104365400597f201fc013807900f600142d680810e821c6459283d0800b01dc52d85ad00da01e401a8027001206f413c852f04e6020c30485fd038a05ac002889112ee0dc45b58473115e0094068835912ea167c1008349009a01642b3816907b203dc50286a0810725dc03b85ad14b601e434f806d04e600d4013852f16d60c540b586bf054204ec0d3407f97f201dc013803500da01ec1c983910daa020c1ca8a5b00f616b403c8035004e06f413c8005112221dc46e89df0c120dc403f8473004a0d64112812f164a0b32041c741072a01e4041802708e5020e041808104e5020e52d8bf90b5a02040b5837b01e6039c07285fd17e6229425f8811104a2c0c41686bf0dce224c0694081964a1c5c43a407f915e235a03dc677004d01b601386770e2e01ea019cbfb0a1201b4019407b8f12234c03cc0270a5e01ea01acbf900ee00d4013852f00f6156432786250e82258c38c8136806b2fe403b802700f22fec03f803501062fdc5b58081072a2c0c0438594810314bc03b802700f62fec03f803501062fdc41b80790b2a02045f9887903be2eec3e184de810f20dc37687850e121d3c10b866f0cce0da2041c3870dc100d65fd8035070e1b8201ac083060e14bc5fb8035118e0e545b587fc806b2fdc0568034810702b403f80770c4a14bc013807b17f616b452d81390cb219945f981330c4a020c1c386e08107009c03b852f17ee020c43c8b6b141a03e2041cbf7072a21bc330836c80ff01fc17d8bf280ff009c3a0816502ce0a045fd86e100fe02b4013874102ca059c140852f17ee2dac46389770d1501fe013874102ca059c4b1852f00ee01e458180f10d5617f4352842f17e501ee14e885b055901de013852f00ee01ec38b841117f22c944908bb70a5e09e43f5407b97e601dc2978bf9121e05d203cc72f0e261d0203bc2790a5e1fac1c8839300ee1b541748bf880ef14bc24a407388ee09841ed4061801209e40308091022605940dc83ef0a6621b41b28677036a0a7452d8bfb03660ae43898b03164a2fcc03b8713102220dc3838073023501de08a889304ae064c06b4073804a14e422f4063887e018a030c165037221b45fb8171164a01765b580e906ae1f0c4c2845c80b7061471084830151015e439855f017e0304014404b9cba140c0cb8629087e388470684831316037a022cbb70ad500fe5fb83ef091d00ee048828b09f607f2019c3590b3d00c62848bfa805738840ae4029842214dc10e400f809e23fc33f400980121c5c299853717f229d4581841e80132fe4007827d17e60fcc018803f070e2fdc023809500522fec02b82f3039614240158391072625143ac8395009600ec39587af176e011426c867b001229d402e83750f9e18f40198bf70c7622b44158661052212ea019c3db14c200cc19d8335048e018439d403392160b2425e89df04e600cc4e386bf0b4202dc06484b8807f00a401f85c707e62fca01fc05b17ee25cc5fc8bfb00b62fdc018802b0076012c3958029001e09f45f983f3008e0bcc2a08057012a00fc022cbf914ea19ec31e804480b72fec014803112d200ec5e08bf90c76003c5f9805700b623ac47480ae80b700c4014803b12d22f0453a88d88097216c01d404597e605dc123890b059215e42dc403b809601140188029001e00ec5fb404b801e00a4018803b17ee09f40e58269053a1c5c22784fd09ae012c5f983f3008e0bcc4628095007e2fe2022c00f005200c401d81cb16e205dc26b827d00962fcc5fd83f3008e0bcc02d824700fe18f410288c703d20b0201fca75176a2fdc5b8803f14ea2ed43d987b50fc6109201fc823084a28545008661097500ee4b4827d068213f40e58bf3010e2fea018c03103ba2fe2018c03105fe003c01d827d0682053c43f802917e60fcc022895507b62fdc5b8805b067900c601f8bf716e20734007803b17f21bbc53a803080b7242c5fc82c90af21bbc254403f801e09f41a0814f10fe094401f403b807607745fc403b97e60734014800f00760fcc0238045099621fc40d814f12aa2fdc13e809516e21cbc17f83db14c2135c5fc805b00761ecc3da836e80b717c402d829d1201016e469833d0066242c1648720808b23ac5da88e910c621c45fc403b808a00ec4c984c717f10116007881b0e5e113c5928579061500ee3d7802917e60fcc01d8bf8807f00a45f983f30b8e2ed4007881b0e5e113c5fc8a7516062bb201dc5a50b8d00a6007802900760e441c98759070e2fdc1ca81cd008a1cac592827d03962514039826f0782237c472829d0e6a16b448a8a5b17e622d415e812f008e093408280ff012a00ac01f8bf314b60bfc5fb8491055e252c4ef81a2807f00fc41388130d3a09742cf403f8e561cf420f403b882207340228029001e09f402d803b17ee00fc039c72b164a072c224826f053a16b448a8a5b0d0e15a43bf88d501ca22940798821102220b407f802b0fa900fe0078153029e016c014899517e500ee20881cd008a00a4007827d07de)) (q (ReplayFast.packedGroup 6 0x6c413c8bf90b8e09a426b8001043e086c0238bf900de19c41448a85010d011e04680068053009c00481b104f202441d081fc803b007c013800f1c4202ac6cc812b1d362fcc17983f3001239740d8827917f239c4011809b0a6e171c53a801d004e007c0528279036214dc134829d001e0024320872f17e6402474d8e5d1c4207b40558d99025610fc4958f29033e11ac0238555069e2fe40ca801302ce2b5c015825302b622fc02c890712821f4c01d901f0a4200a200ec007005a02441d080a30732007402f8b0305de118c1d1409b804e007c5fc8a75001e2fcc0d88279015a1c5c3208269053a02a42518167002612041298bf716d6026c225812f109d00b601380a5001e407c74d800708ce09e40d88269053a0024320872f2012397471081ed01563664095843f12563ca45f9819f004616147c78bf91ef2268401689070e8d02b629980a997f202a2055c02717f21ad436f83310e5e14dc53a8b03083d02a6592841a814f007c013868907121b52007c0270cee009c13c81b109a2003c5fc8a750ad9003e5fc8a751606003a027cf29009d0256053809517f20ba2053cbf7000e007c205843a812b2fe41838977176e023c5fd850f09461cac42d80a701520254454844b0322056204ac02717e60fcc238872b12ee2edc04487c10f862dac53a85ad14b62c942b0836f105a0eec04a40a9803e009c2658bf2814f007c013847f09962fca037c027036201ba052cfb9003d00fe0138297007e0aaa010c02704f200240d8838f05360a3c01084fb078500be01383fd09b61c7200ac0070a3e00ba009c027002600540dc806e805f009c0038bf704f200ba051c39f004d00460138011002a0c3c38040a1804e045c1ac82330e8901de01385330381018601380fd00ed0016002806080bb001402e4057800a015a022c005008900b6002802c813b001405a4039800a00e204cc00508f1025e002809680e300140384095800a0ac2047c0050f91023600285428117001432e4089800a15aa043c00516bd00a64608611026a00a202dc8fd00b5011e2c28583008d01665fb8f791342020201dc05917ed0086048837d0702008448c803a80b7028402d40838bbe06640838e0c80d3184c034837a801b06c4006408188ce049a023cf8f008d01f629b826880eb037406d869c80d3143c0bf40599ef2016202dcf9708d901564d280a2808f029405e8467135d008e7388752800f001c5fc400f804e09e40d88297001a107c0b0826c801b009c29b86a2800f29d40238b03004e2fdc38b800f001205d402a82e9164a107c18980230a6e0bfc13c800d0b9a0e147c780071202104c198829d0e0e0c643e886630cbe180c080836e80ab05d45fb8a7516062984011c717083e0c4c17f85370671003e38b8a751606003c29b841e801f2c0c1898bf7008e0014013809100d229d45818023176e2084216862504f2023c007402385fe01d47c780470012009c58180070c9e192c31082c30dce0dba007c1b1102204f443d40079cba3a6c0238e0d0332065c01383311b3206142068901052e012c02d85491ef6001438b8461015638844c5827906823ee41a78bf70122120c0348b031b0a023c066890500461c0402a8113201207fc49882070aaa39c43b080070bae003c3e98f970dd600e203aca7516062ed450a83c8808f009c0d8804700662fe4592841a808f011c3978bf914ea2c0c20f4047804e2fdc0488bf307fa011c29b8bb7176a0fc403a8153029e1c0412882f905fa187c2dd807d0fae182406c829d063100ee1ac803b050901fe4bb8a5b02d900a60148005021d01e60148005017d01de06a8bf080cb06c4032407584f2035a034c3ef004d0106004873e801f003c01b4035801239740cb81ed050e3882000c027070a2fdc1c88b6b006a2e240348001132625743e48bb50be20b7c0df827904d22fcc1f984cb00ea17fc47287c6806b0e145fb8993004e0e4403b806917f200d44f089dd16d601e402082790c0e2e240008ba5175a17c416f81b10f7e1a8c13483bf053a169c52d869f00f61be43c7878080f7277c4f0827303162c7405c4079870a2fdc1c889930a862fe203bc38517ee0e445c489930a6e1f245fc4041870a2fdc3dd8b8900822fe2036ce0d00b500a6036802880eb298450583da80df1b5443640098012009a036c0050405019e3e1857280b319fc026cf8f08ce244a020cb6b176e29d44cd4035971211cc01a402f891a0fea00fc17517f1007600b801d003e00ba01fc15f02c226e201cd01f00ad00ce29b8bb70c8100965fb8b6b0ff900165fc8b03000a1c5c5fc8025125d00c613c84d5019900960138685000a14bc38b82ad053a0094018839517f200cc3768747164a21bc01c403380620e442978027037a0e4c1028bf9160601dc3428717055a0a7452d803f000616840ad878901161e04595812f0066136201fc031004a009c342852f000a0ab45fc8a75053a1c5c1ca8a5b16060f543ee803f1682107a01fc613021900e65a0841a806b181c19b87ff13a900c65f980050e2e2fe401882ff164a1062018cbf9004e0fcc29783d902e900960138009037a09e45fb838709ea0fbc04884f7007e0ee401c806f02d2009406b804317e50096013800904f22fdc27b81bd09ea0e1c1f78091077200e401f806f02d203ec0188035004a1acc5428bf90c4e) (q (ReplayFast.packedGroup 5 0x2c94004802700160294000800317ee3de400b86c10d6a366402584610102119c7c78e9b036200d4299808300c6058c3e982431c1a38844c58a5b0b5a09e448f829d10da1c6480f89770906056c3e883d1025e03143b08037009a21cc240847d013a01a4289838b139a141a00cca7516062bca00bc00b00060294013901f17ee119c4bb8f8f1ef206c401a82ed04f23a6c38b8b251e52187400b892b00d601640b187d304862fe402b841b083200ec03e8ba5175a3d4c7aa89c906f21cd44b089230f0e0c6c15f834c802f2c9438b86cd0ef217fc096807e801f009c0058b251c4206c413c84831d360cc413487171b320a744c587d10ec21f9c045400b80123972001cf3d0003009c00180010a6e06c413c82650049000e5db8001804e00a40d8802d0082009c04a802f0052000400c80170016000c5f9849307e6063a005c0271c1a00a429984d717f201c473880951b320004007802f17ee002400c801b0bca120c00b8e211b0a1fd4005889f00ce00ac31b801c8057009c014853304f20c1c000801b003217f42398801063a01845f9400b804e02945fc802f17ee407c8048009069e003c7108e5d03da00a429984d700e21b3404a8d99025639c42e2820d005624fc7bc846101021f4c46084671f1e002c116854902c6155404c8611009e0132020c86d004b009c014830700022fcc1f98361008611d41954003804e1c4c000885b17f22fdc5b580290a66135c18380030c4a009402980f1101a01ca017c01f004e00a4299800100a225545fc8004805b009c014800117e60fcc2264029804e00240d8827917f2001c5b58a750002000c5f983f305e6010c35e897716060b242dc8367057209cc4578093076207e200ec821012d005635a8d9900d9000600f802700522fcc1f9801d11860bcc1f485c7001206c413c8bf90e2e005400f802700022edc00e871717f229d45f983f30b8e264c04487c30f822c941b78b0315ed00565fb80150122004402080a700ca0eac292832d06ba136c0248b03073600bc34b80a08053009c00f8bf307e600742e3899300022fe40038a750e2e2edc02287c30f82111200ec00117f214dc299800714ea1cac4bb86ff0f861f042224001800214dc0564001803e009c5fd800105aa0d6416b88a917e60bcc1f981b107b6171c400864109ae0cd4076801d004e06c413c8bf900de11d4042828908ae1a5c023401d800e00a40164001804e2fcc1f98bf9003a2e240008027003a09e40d8853704d2086c10f86410e5e017c25184810895017e01384d7001e217c5fc800716d6022c3f3884e80030004299800712ee023a023c2c91375000600f80271712) (ReplayFast.packedGroup 4 0xc5fc800105d1000e0018b250009000e4bb8002800b2fe40018001008a1f0402e400397f22fcc0038bf7004e0014013801f000214cc13c8a5b05f6024400181e5002218940a34003803e0004013887905f60fcc04881e50022094403b803d006204e2000c02700163a6c00080030cee1b0400a40038016009c00081b104f23a6c0038977164a000c0048023001a14dc03e8ba5175a0cc438b829d0e6a2344427810900f61fc2006c00b00023a6c0048023000e25dc0468bf88013009c0018b250c523664198853708362fe2001cb25001a106c5fc4001804e000419885370dbe004c3978bf914ea2c0c20f4001804e004c13c81b100020a7403e82ab0e5e2fe453a8b03083d00060098017004e000480f8a5b0026001c4bb81b1052e2c942d68019004e00040058003014a095414b872f0026001c2338f8f1d3606c401a8d990c52018c21f892b013e26642d680090042296c4bb809104f22fe48048b6b0aaa2fcc794861d00aa1f4c01c88c100b6157c00780791c1a03bc3d3874702921a3a00cc64100662fe42b08a750dfe031c03a80b3088a040c405401797f2009c0d8827900fa2c9420d4013803e009c00481b1002614cc4368167090a1c02004c1b1001222ec0068717002e0034659803f17f1005e00c8bf88013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80840008090000000a00080000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80840008090000000a00080000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80840008090000000a00080000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 159, 173, 175, 204, 207, 215, 230, 235, 243] 0x80840008090000000a00080000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
