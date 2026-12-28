import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1558fa)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x10f18d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c31847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1111d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b9)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0x12789e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422744a88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15787e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc598a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15687c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45288d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe61ac31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x63e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x10218428821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x10e1d1)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(finish h)⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bd)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1111a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1121ed)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18bf102ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10116f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8a1)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x1a224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469853)) (.fork (leaf 0xf61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639c71863)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b5)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x18620c21803)) (.fork (leaf 0x1622b44682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1021c436851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x17a2844e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x10f1cb)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1141df)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722d454839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1568fc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b3)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45282d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x185703604)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bf)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18c7112ae)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102169) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x111197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x79072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b7)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c0f644698ae61562233cff704763fe2232cbe707b1118e34f86ab0da511863668c0d0d9d116643386890d69115e5f183d288ab1d6c546445382d207a20e6c1cd16c9114619883d886230c445b4444f8476167a226c55716dd110e15982ad03c5110639a81e888730e941d081ea838f071c5b24437921e30cc4894429932a10a2219c3eb07a610b61a9835503c510a64cc81ec8217042408581ea884b2f143f74423925624bc0f444218aa6107e1a8834f03c5106e4888b68837f2dac4b481bf12d9106619f833b03c50d161a2834303c5104e18b831d03d5102680c902885430a8473743fb854239b21fcc2a11cd50f7e1508e6887930a84733425b84b6360a1e1c25b1b010efe12d8d7e8777096c6be43b984b635ea130c2611ae90e3e1308d72871709846b8438784c235ba1c1c2611ad909e613c8d5686ff09e46aa437b84f2354a1bbc2791aa10dc613c8d4e86df09346a34359851633c21a0c28b19dd0ce61458cec864f0a2c675432384ba333a133c267197d0c861338cbc84e309c4658429984e232ba12ccca10532096464942fd8532323a172cb5b0e410b6e5af861c85ab2d6c2fe429596ba0a52161c8bf14710ade1f183d285530d2c0f142a785220c22152c6eb0dda2dea151ce811d060a4e460829316d10a8673180011cc9070e0e18b64805b0ba401682f0853f2abc521429d998e3324047c65f011e2daa13ccd4b04063532130cd690e7235aa12fcd59176a356a12dcd77040e35e212ac69116cd094e69b8d35175a342a127cd1f01d509361268d311a3e0944126827b051634c41278ce119e2340c126828b04ba34c41278d331a2e34646858cff19de0a7466f425199ea2eac67b424f9a3e335c5d18cd8849b0a7c129828b19e609ec672827919aa099c662826104a2095412d825f049e0934813902518a909361268c62849f093c638425f84be31ea12dc25b1911095612a8c9884a30944654426184c232da129c28b04f6097413382711a0e342467b8cf119c2338c66c8cd1197e32c4150825904a632446498c8d190204d463f42a199423274362429f851609ec12e8d1b1a3a342c14d8d0319e2338c14ecccf198e2e74664429b9a1633d45d38cf685330a6463e81ff18fd0a661298c808517339c1028ce884f7097413c8cd284bb09ec145825d04b2094c6518ca5193a32446498c8d190204cc63f428b84e232ca13dc267198109e613c827104c232d213cc267198509c665580031959099e65c820119750986128825d194d094612a8251192d095612d8255190d096e12f825b18f1097e12f8261204a408c6294261849a318212fc24f18dd097612882591929094612a82511909095612d825518ed096e12d825d20464084628425d849a317a12dc24f18d9096612882531905094612a825118e9095612a82592042407c6274259849a317212ac24f18d5094e1288c7304a6095480e901b189509561268c5884a7093c633425184a2094c80f901d1899094e1268c5a84a331a4127cb5d18c909365ac8c56801700245fd800a849700245fc800a847700245fb800a843300245fa800a842f00245f4800a841300245e3800a800f00145c58006840f00145c48006840b00145c38006800700145c28006800300045c18002840700045c08002840300045bf800283ff00045be800283db2d7c5ad8b7683d72d745ac8b7483d32d6c5af8b7283c72d645ae8b708383234c00341bf919e001a0dec8cd000d06ee46580068373227c00141b7913a000a0dac89b000506ce44c8002835b225c00141a99126000a0d3c747000d068e3a2800683431d0c003418d8e7e001a0c3c7010005060637f800282ff19fc003417b8cf6001a0bcc679000d05ae324800282d3191c00141678c8a000a0b2c63d0005058e31d800682c318e4003415f8c6e001a0aec635000d056e319800682ab18c400341518c5e001a0a7c62b000d05263148006827b17c4001413b8bde000a09bc5e9000504d62f38002826717940014131800e178c002412f800e1784002412d800e177c002412b800e17740024119800e176c0024117800e176400241158006175400041138006174c000411180061744000410f8006173c000410d8006173400041078012171c00541058b7e0022081c5bd001104062dd800881ff16e400440fd8b6e002207bc5b3001103a62ce800881bf166400440dd8a3e002206dc51d0011036628d800881af10a400440d388420022067c41b00110336153800481970a9400240c785460012062c2a1000902c614e8004815f0a6c00240ad85320012055c261000102a612e8000814f096400040a584aa0022051c253001102861278008813f058c002409d826e000204dc13500010266099800080ff04c40004077825a000203ac0b1000901ce057800480e302b4002406f81560012036c0a9000901a6053800480cf0294002406581460012031c0a10009018604f800480b701dc000405980ea0002026c0710001011e0378000806301b4000402f80d20012016c063000900ae0178000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xfee24c8f6c87f30fe42c88f5e87f312647b543df87be16447ad43df89323d9a1dfc3bf07be0a8c74643df8b2a3a6a1dfc5931d510eee1dd83bf05463a2a1dfc5951d310eee2c98ea687170e2c1dd82a31d110eee2ca8e968717164c7524387870e0e2c1518e868717165474a43878b263a8a150c2a1070e16bc72943878b2e39821bbc3fb06ee16bc72843778b2e397a193c3f9064e16bc72743278b2e3972190c3df064216bc72643218b2e396a17ec2fd077e02ec6b0838a85fb15ec6c6429d853a0eec1c383771abd0a762bd8d8a85330c9c2bb829d06420a6417e85988a9b0c8c28281e90c1a1532210cb6f0b1a1082299cf271e5214cc2cf4551916a1542302c2010c9e192a277c34d08020ef203cc201010201e2272c1ff0a9912ae10184aa88df291c52484ef09c90cde1008083066e01e214fc20108dd0a3e1468287051e0a7c5b4455b87362e841ca41978d6e301435e419596c606545d881968aaf2dbc2ad8be70aad02ce10280b28bff156c5b745538aa62dba2aec55d16dd17f610488908be71e6c5b1436386c62daa2f8c0011141086610c8ad0847708ec59a45ef800e235a2dac90b16d1092e12585b48bdb21545b345eb90a22d9a2f4c2050d05179e4b58b6a84c700041314217842e276a21bc43716d1179648a8b688bc724345b44139840604e21b2c36516d50d9e1b38b6a8bc30dac5b5442b842e10aa1b4c36916d5177e10080788bbb07fc01941c983922d92155c007055505b6103816c838b07145b2419b83362d8a2edc19516c501ae001806a832306445b145d9832e2d8a0ccc19916c5175e101870684af082412b430b86162da22eac79916c5174e3c98b628ba3092c5a5431386262da2184c30916d1173e0058b508b9b215c5b345558aaa2dba2e1c2010c95170642c8b6686f7214c5b34339909e2d9a138c00b0b8102ee1bd80bb1a7e094669a8d370dc502ee2e183391a3e094419c8d1f0b8602ec1388d1119f20c9c2bb829d06420a642cc82fd19162e4464642519a16343c1288270817733d405d8cf689933c9c2648f288327064c5b145cb818603040f145c990c6197435c45c7866210e41b645998b32327a19cc3391a51160e2c18fec8b8b160c7f545c3867234aa14ec29d199515de2bb8cda8b7f2a9c54645bd9f8e2acc7e445bb9daa0c7c76b456984020cfc2b445b99c16207470645b79e4e266c79445b39c16208c70640c585d2031417545af9c920a6c723459f93562dea2cec3d1174a0f6a281c503157a2da22cdca990ab1072e0e58b6488fb0cc41eb43bd87ae2f5c1e8436f932e264c5bd43418a0205cc26943238eae1d7c0f4430f968217fa14dcb6711110a2e33886cc84f711f45b74279877a266c5b54261861e2da212fc76f0ee207a212ec1ff0be505360a6871d16c5096e04e80ab03c5093612f859b04b609841338d6704f20d04191824d04ba09ec1458d471a6a352467a829b06de33dc69b869719910dbe6678ce306de33dc69b8cd90d810dbe6788cdf19de341468b824f1a590c8e1918cff06de094c689434186de094c1a08d171a5e09346a4459b8af6364212fcda51b46166c6c9825f1b29166e1338d63071e0f0c1bfc57b1b1d099e1bf859b067234bc13383411a31166e6a283391a52347c6a18d37175e34d219cc2671a2a344c14d827184b233ea133c2590646340212cc3390b36167413382710b3209622cec29d1999166e2bb8cdc8b33166464d8617193916665b48b65193a017464d45979caa082472b45959d1e001c74845939d3a0af474f45919eae103c7ac458f8b1e3ef454f8fbe8b1f2d8c7de84ed1f7d160e7f485231fcd1606804824b20150d66808800b20250d061918d0506b215dc13d8ce086470d042c0829d064516062bb8cde8af736145b387731b0d08de70582371c1915de66b867319b115d669a8d370df21bcc0f645719d9e3b8c7728ed51dae3b245ee8ebe8ad3021403c456783da08140f5456380020ad42b1454f9232153a2b1c26b04c515665468c37150d154652e8a42894f3e742538f9e8a9f247c0f6454795322a2a0e0c3eb0a8d06f60e081bd143d153634385f70be5151e46e83d28a7f28846178a228a7b259c5b5453b865e0c940f545339e4e3ca425289b116d50aa61a382a88a630804298807d00f114c60308065043d14b62ac8b6e81630e4405883968a4f279c4f481e88a4b1e545b145238aea2dba290c6d102f2147e36e81ec8a3b21a41208b628a370fac1f686ba8a2f2d8c0b9850d96c605140e881988a17042c0f5803f01c9141646c88db03d113f6225844903c513e65b5896d185e25ba0bcc6d102f21b32279c96916d513be37a86f716f513965268a49148e292c0f686ef0de22dea270cf9d149e3e7a26cc9ad136607b226ac21f1736088a268c86710a113264d389a103d912fe4f989f103d10c361868b68897b37046eb44b998021b5a259c97116d511fe217847e895b12b45bc44b196ca07345dc81c6895f28f46198a4089571c4438344a99fa208647e944a59e4e0e9c79444a190ce2d9a24fc3350aad127677c8f0e89333d8c10b8f6489173fcc245449386920f42248cb690a020c32233c4671ff9122e2338ffa891329245238b7a881f273c2078b6888ff15b42ae447d8aba2f0c2a9447b96ca122424181c888eb2d8c3ca81a10f2511be342864a88d7) (ReplayFast.packedGroup 6 0x1de46d387770ed209323bcc2fd04991dde0ec8d928ee73dbc4fa8f70881335640a68d5a85331dcc14c85fb08111dce5b18409008a0a623b6cf4d07e63d2a3b5d00706b11da613380ba82d305a40b386cc88ff2dbc2c6847e828f07440a347678ce619c41ca41bb8376290201bc0370bb904d609a81330d99053e369814f0d99057636e815d0d751d9636f86e116f51d8e36d86650dad12ce60284b28ec307b4303852080931b6c33286d2806b00d402485dc8ebf13ec269429f8cd60a7a3aec8bf14891d66144826287e70fcc4dc8b6a8dcf00ec2ee44618ce2118203dc09300f506ee0dd8a388dcb1b9c3728b7a8eaf0b143aac3fd0b391d4e77a87239e1a3c7c39141e79b76079c6de47519c16209c706474f9b5216523a6cdc51b8e07646c985948e973c1c14ecf1b1e5d0966335880684a70964129829c8e933b7c3a3ceb31d911d166dd87c51b791d0e7ce8a631f3d07666dd81d91b791d0679383b71e511cfe0af85248e7b3e047c8473b86fe0f0a39bcde31bd51cce0a5821c8e63382c4158e0c89b33c9c26c8f288e5b04840f5418d901a0634403472b858e0b040f1443796d2103c21b86068e47192c315864d1e86193c1fc8722824b047c09281ea8e533c7c799407b80f6177a392ce7104ee39ca2eac0550d85174e2e9815b0ba91c8e32d8f770e3a1c867c2871f9f2a3e9a13cc27903d51c7633b859108ce18941bf848b07851c6e40c81ec8e2b0f5c5ec83d28e1f37ac6ff46518ca2170a0d3ca1d034e2892385c6d718121b42333c6db0cce1b4a384c5730aa91ade0b0815d0d6d1c1e491892116f51c1605e80bf03c509de455827716d5140e28185010b691c0e26f804305d11c0605e80bf0d2d1bfe55a85ce8dfb19cc04b86cc8df72d8c2ed8bb3033509ce5b5827307421782062cb63018a1a0c2ed46f7867230742f646f58a3a17b2379c46f0cc217e40cb46f1880202e41ee46ef827e056409c417f827e05bc09c417b82f605fc36944ab8eaa12aa376c6590db61ae2375c9e113c607a2374c2850d051b3e33288190d97204460c880c8cc3292c52681ec8c0b198430246c996c60754363c04103291b1613482628d8700dc05f81710bb91b06146826288ff11fc5b74147828e0662359cb6f0ae61f7429646a996de15cc0fd852c8d432dbc2b781f90aa919fe01d867e8d3f21dc42e85ec8d3b05d419c4697888e11140f1469196c6139c0a5868783222eec0c9468583361a0e0e881d503d51a0604683628cff09d427382e88cfb2d8c02081d50bb1166e3ad859a82fb2d8c11e813f032500e601c817d0bb919ee34985c285930b2416581e2836f22e42f841ad835a06dc51c4679837206cc51c462b9e663cd42528f1b1dfa3c1a313cf7f1f250f7e7b98f4f07bd188e7958f3c8c3f0e1c78e461d9e063c7230dcf031e2d186676d8ef08c2b3abc76245979d5e3b2a2c9c5970b25184e7088e268c23384471645678ace37ea305cde71bf518266f38e0087730ee46eb405380a636ca2d8cd991b6516be0298dac8b2b36646d643c98792187c79643c9870e187478c4387870e186c7824387864218647794321854616bc76e42a38546165476342a385460c841c383c91cf10a8e1518eb08643167c19086151c7d167e2c786131c51163e2bd86111c2515ee2b3860b1bf9159e2b386091bd1159e1dc859f1bb10ee61b8857b1b850dc602983b91b5d014e1c183711b3500ce007800d03fe014c2218032865f0cbc48e8925064a159a2c0cb430c45105e5a08722852f105c14b4129882e04a225bc5b1096d096612c862a853b0964692829d0b1e34f21c1c2590706160469345838c42160a254c4a90c4d19de31086268ceb3e6c7d646639f323eb232fcf9b1f55196e7cc8faa8caf3de47c5464f9ef23e22326cf4707f5192e7928f388c933c8c79c46479e4a3cda322cf231e6d190e77c8f108c833bec787463f9da23b9a31eced31dcd18ee7698ee88c730efc75d42a19c660a8231bce35054118d67038e1c8c67382470f46319bbe37ca317cde11be909361268dce8c5b09346e6462b9a4a0e0a12cc62b04b233f2315ccf91a210d66800835887873ffc1ac438fa00240121bfcfff200902ee05d8db685fb02ec6da424d817609346dc426785fa367205dc62b06fe0f0c1c780bb04ce3592315c2fd1b4118a617e8d9e86b3400c1ac44679fea119a2c1cfe50b05189e7f185828b8b3f842e246259fbe1712254cfbb095118867dc84a88b333edc2cc45919f6a16622bbcfb10aed0fee7aa83fa87f33d4c1fc44999ea212642c88f5c893312647b4461f9e2a1876780861b9dde186676c85af9d8616561518eac877f39fc1df43bb9cfa0eea1c5ce7b0715164e73b838685470f242c985951cea0a8c74245958b2a3a4a2c9c5931d410a8672282a086ef390c1bb43279c820c9a2cbce3d06410f2630a83c90b2e38ec2d78e4a8b2f165c72c46159c4a184e70786119bf2182e6f286099baa167e6df857b9b560ee61b88d96870734ec14e43718b1e15ec1dc83831aba34e41b8457b8af636222c7cd230b0333e46864299991a0a62204cc8b05310d6620483590b02403a1acc359202d1026204858f0b0240322c7c359202912a62548fcf0b1e3f12254c4a91fb116662cc8fcd0b1e3f0a2ccc4a91fad15de2bb8fcb0b1e3f022bbc4a91fa90fee1fd85911ec1))) (q (q (ReplayFast.packedGroup 6 0x16dc78947379c321fb42dc8736918316b41a4855c8f8f36ec3e38dbc91733b544928ed6916715ac12548b1947230fc51d48af8bee07a2456c00703d922ae04380e4914b19b4366486d96d6265443648a396d2142402b830891431cd42eb489f8a2212ec54644ed89da2a645b1489d90b22ff4376489b9c72206c71b40bb817636a46d848999dda0d3477545118a22225e5578b6881430874050821e912b15f41f284dd0495224e338814e84ff09fc13148918d261a540f4488f96d2015c202830883af075c0e98b78911b194c2e1488b857a0f4a444ca8f183e2a12016c3e304ea00b2442cf0b1f4e3c7c7ca8f3310821f8a441c33107fa2172440cd950b622d8c6e28dc703b2369c2ca485d855e217243dcb250b9d21d643e86890da5218624c87ff9e5e3cc42db8f130c351ff63ff872f0ffa2182438c8790dbe1b5a437c08d043921b645484b286470444191460f8c1e1834184486987d22de2430c51f0dad21761f183da90b3196436d86ba89cb3e8c2cc4461938e1182191c32309c9215e70582311c19214e5b58369173e1782428c87d06711e765b7856f0bfd18ce3198df71c051a2e1bd87688caf004400b82a9050e0ff41c8464f9a3e094e34582528c9b193432b43fb87f6195a1c5c3fb0c9d0c9e193838a85fb0bf46e440bb8176372a32bc79d0cad0efe3ce8f8687770eec39283bf1d79212e1dd8eb890770eec75b43f99e8a0fe2288c51116c9206e120887116c52066458881a8fa7045440c46ef822a20ea340cb6b0afe1a020a3c14716c51a7e1fe82af07b110de1fe843689d3135c27384e916c61d6c2ac467b8d3e2d9a32ac7d30caa19ea15fc16f0ddd00e615f8038806f014401b4343888a0d0a423c91d0a7624943b947958f2a2d92218c431068e0a342b146f78dee2d9a422c5ad0a4614b22d8c6290b61210e06e8b7890833d0c1fc483f8bf60ba2389c7130bad20ee088892b117a206241cc78105e120d621d843d03c520ce2fa825c87bb10141ee483193ba1224147482f8c9a193a01bc0b702e200da416c329065a2de21dcc371077212f40ec8da680bb01745b2406180c20194110479f9e5e12663cf8f3f093120a60378075044101a603480710441208e35c8bfd0d75207e3ec87d703d11dae7bd8f811f2e19d433b84670ed6122c31287850b21174658785d08a3b2d9c28e881d86f630a42f5432d9daa0cb476b481b8dd622942f848198a4e229c2f843299dae0ca476a48159daa2f7476b46238c460f7a2ffcb6f0aaa2f942ff474d8c5236a46d8874d16c9204e5b3887310be17b2407c76f13e62a12405cb6303362e4c0cc47cd96ce0ce460785cc8ca31f34337865085872abc1614809819607aa402c21d00da088a401cdf70b721fce6ff8e148efb18e4717863f06ee12741dd86451d6e1934766864f1dc6196c77b86771e16119c78f876b1e66122c7a1862507f21644390c79d0e4115c62b8877c8eb3382c70685b3105a2dea1a1c34304d20ab43ac47ed9c3637dc6ff426196d209845e7830c895b1d4439881ec894f3e747cf84a7095907d61768bc905d507c60f881f516f11fae04b85de8fd302d405b81e28fcf3ccc7d38f431f2a0fe43f1c79d1f091f565e483668fa3053450d47cf872e2f3c1ca47c5850207aa3e1c87d100d1f0602b84908f7f218c32e86b48f6f2d8c26f87b68f7b287c6098a248f7726cc33087b980060ec40f547b78086064a3dac14304391ece45e85f083972d940e48b9503951ec609f87af847a0872122c2450439114e09e81b508a51eb675f8ee10f573aac30a41f78086138c17441ef9b7636f40f781f703d5147e36d851e8dab1b4460386d4813f087404f82208c2f0ccc14686c480bb017430b8b688f5301c4034821a8f4f15cc1b147a596ca055c0e881c88ee7081c0f6476d8b5a17322f3c2550b8112ce5b584b30bcd1d4e2de876d0ee63b9477b8edf0ea5099e2048da916ca2d8c6ca81d904ce36c46e247238b7a1db43b987228e3b16f438e45838b7a160a326c76d0c990f7e3b9876d07bd15de2de857689331db424c4629881218a22c9c7250b250e2e392838a8b1f102414c858f1c590eee39283ba8c731c9431c42fd88120bf23d1c40904cd014e14c840900a502ee20480ba870f0a643928409070e3c5a151c4090e4a0a64151456788120a642b3457b88120a642bd43218532102439283211de116be14c84090b5d167e20482990b3d1e8614c84090b1e389a1dcc40905320ee21b8c40905320dc21c1c40905320e0a129c4090532094a318c24d0c6118be126862e8c3f102439282990c3d19de2de8676895316f425445998b7a16622c8c5bd0b21195e3b986568c9f1dcc32743f98eda0fe21fdc76d1e920fea3cfc7731ee91e763b98f768f371a3434781e88f330a341c8479795262a5c5bd45f383da198445a8a3e88571e042158b788a4b2d8c2f98c130a491e560e28bbd03991e4e5b18043047a1a42197ced5065e3b5a3c7ce0b046a38323c6c3ab07662de23c4c31d007e0bba3c3c2b50576078a23ec3e708f91a2e67a868b19ed1d2e5b58eff094a1d2a3c2c4e11f4d1e0e14c8409077236a23c0c31906362de23bfc41305060c4a3becb690b763b8a228c3e708a11dee233862509161daa3bcc5ad0671096643e87d904b11da62d68b6e8c5b0ae41f5845788ae0f52126c4090c5a) (ReplayFast.packedGroup 6 0x3c1c39d437b965612ba0dfc13f027106661a4827a831313143818b6f0fba09542a884c10976130c0cc8bb1027e06fc1f988b305e20ba406e8025031210b42aa855307b626742b2820d0202103c17d80cf16d205345b3837b106e1aac23186d10cca1834303866112de229c40f437b93ba12ec262894f0dba1b6c371866104ae14fc14d837a837f06645b38b65098613043ee819f037e04fc0a684c50e062dbc12a85510976131c3af850116d227741e288670c820094022842d10b21aec2a986dd0a3e19845958708878b277412a894f0d6a1bb436e85fb0cc20ba429f83e915320f140e981948f172ca416146f98df2095a1bdca6b14ce0dea384c72f095d1906174819507d2074c1e241998fba066411c823f16ca2dbc26084c5098617fc1a4864083332d9c40b8b6903322d92320c565123d0f165b782e9078a15542a985650202034a0cfcb6f067a1c220ccc4c50e062dbc3ee82550aa2130425d84c7098613c44ee86410976130426284c709862dbc3ee8867032606644d88025033e04e421685550aca15ac48f4641929e1b7436d86610c820fcc45982e9004a1f643eb85ff0692159420487bd114e1532320c6410d6a1e443c5853e92c308140f6494f832e17ec4c986b8927724ec1ed451b808a146a48fc4f109fe26e247ecf27075a3ca244dc9a903d115462a88b6688372da420d8c010bc9226648e81ec8533188c14c8843894a3bf23fdc293147e306414747f98ff61fe451c473b9e36210479787e309323e547c08fa71f2212a47d184670b321cec392c6250915033e067886905e1033e06e80ce81a70ba417680d31085033e4348b79019e0f6a33ac3490ead19060c987b7123d102627f89b113710f7e44c89610c81016e44c896100b50f264b086748773253c47e83b88533226447e894f11360f7c392829908120f2479e42a191322584150476b92c21daa3a9c89912c21d4a3c1c94f11fa1e0a391c9610e451c764b0871c8c33226430c458f91fa253c2c746439132190a24ec8990939014e47e8052870f226447e894f11360e1a151c8fd129e0a8a2b3c8fd129e159a2bdc8fd129e15ea190c8fd1132253c19045af91fa16ba2cfc8fd129e167a3d0c8fd129e1e821b8c8fd06e112f64a784bc8c63253c318424d929e09346ef8df48c3f22644a788fd1136187a233c96108cd122e4b0848a9393226477a49bf929e37724dec94f1bb526ee44c8ef6937321a45bc83f707b526c611c81d3033126560a5856f08d9263632e8863121a055435a490d90c617244ca81968aa32dbc4c68357098212ec26284c30a221e740a5856f04f61a840fd846d13ba16345958bf31482290c39a872f052606cc5b2879b04c614040f18b6903fe15440f48167121a26be43e851f135b12e4369490d880224324d5c5c1150217b24d4c4bf0e6a28e24c7cb69138e18342da498d898212ec26284c30a22263440b89a916d1179e4c78a810bcd15865b785610b0e15724d4cb6f06921e740a589410ade09ec35081fb08da27742c68b2b17e612bc52187350526098c0f181ff03d2269e329829e902f130c26084c50976205a4d2cb2913ba22fc52149a18d12147c35f499d87a62ea41ed483990d220e24c6c4c109761314261898d16d2205e1a08b648e37205c38d499b8cba218c344851f0d7a17244cac5fb13270fcc17440338076030c019498f84aa17b22eec03b0bb9263646c898b82221f4e45d87d292fb100424946678d12271c33387608e070fac3814979929e226447e82a30c32258c190477b92c212a43bd4977929e23f46f18df70b1d21864b08f7b0c3a3cd442087e310c21daa4b8cb6f04f607e420f420984122de24b7c14d143e31043e8496d9c2e378c305496b95321d6c543496989da176a4b3c22d16f12596308832682832d8c0218b630282139c0c9440b881609c24b1cebf102a3b024b0cfef16563fc2317c94f1bba18ba3f6ce050fd91f063e08b68846b08d411881ea92bf16b42f5495982ea2d924a7cdd11ba61f724a0c7dd0f3924362e5890c927f103c2ce48e996de23a42a9438391fa193c49e8d0b070524f61f5890e92770bec178493580820c740fa49298fc63e52493ca4b1449248e30985928bf717ec0228b62923f011435a491b8c36188a48cca4b0f79245e21c833506d924566f587f2922715bc1114911880a02e41ea490f880a02e41ec490d86ae0f42485c8fd1a3e09441b84907870623f667a825519ed23b641d8ecc91d702e41eb48e997da14b246ec4350f391f763ee8b6691af104c115878091ab16ac441438387060942469c76f0bad234651f8c351481233e0a6814b1439233635d86b91046011440d819290d30f844344773876226b43b948cb9daa14ec76b48c9864e385471548859daa0dde4238ed680df0d8c03785e0864f226c19342a1913618cc70282a11c3218e4717863f06ee127441d86451d9a20bc771865b1dee221438e45939136164a463c89b06ed18de44d86368f0b226c15042a391360a8a190c89b06411dce3b981ea8efb09f413146759f1a0efc7ca86750e3a1e122eec0c300a21772390cb670eca2cdc435837a80b7226c6f886331c060a8439b877c809b013402d839080cf0e6c03383908c833acc76785710c763bdc3208f0b0c8a3c7c4178f330cb62104390871c8ae33b3c2b848c583f60d4404b80789187)) (q (ReplayFast.packedGroup 6 0x3c7c24c864b0c5621041fd83c8906307e43ffc1fb0a821f4e0f187b9850e098a3c6c78d01260e6206fc58701be0e6a3cec2af10d21e0417747958b0e1594296474d855e20e2396c06708251c4e4ee8c19164a1c4a38fc23f11650bc61788b9305dd1c4e54b879709122c6452047078b0e019a378c65b0fc61c7c38e46bf887a20d43c385dc86f723a4504837a8d730a4c1c8465596de20d43ce40b79e123c6c3ff88431e5d014639a87128073014405b80388ca722440f4860d04b9180608d872c8bff1604300424384860fd445945f98fba0ce22e9c42d07a1154e33686548a9f185430c454d923a106a292c3eb05d11316282898e819f033c33744c18a0a17c225dc9c70ce21b4a09cc1430271128676a87071dad10de2fc86dd032d057e1a483eb0de103560f481ff0a99034628186b8819f033c5b184a101a21f744d58b6710f903465b284c309821e745b7834913ba033c5b18a990bfe148c2a9858d0f222cac25d84c50a2214045b4850301a214045b48b6f098613041a485530b1a2cac4ee80cf16c62a64262851102be144426184c10f3a2dbc1a489dd0aa61634595850116d2140c0678b63153217fc29187910976131432c8b670e9a10dc06a889c886f20fc4d0415f88c617e40af81638eb62d9a0afc5d30d7e1494388865302be058c2828197086e1672068c3f30a9e20fc17480d10e7f147c0cb44c78fb2131a35fcb630bf21cfc35f476198320b0a3afce2112451ae6161820c82ab055435c47499d822da475585bb0e91033e067866f96ce1a22067c0cf16cd153e1f983d2834b00ec37381a50bb1033e5b78349019d06de28281b6898f19bc44640cf8986130413d80cf0a9e12ec26284c70a222d943af89dd1656140c161874d87a2179e43e85cf881e1004106456b85be06522a7cb6f0692153a2a8c81b0b81153e26184c516d2033c1fe83d0836f229c4f381b68a37229c0db40cf819e13961a48b6e891b0bc428d82ec881327344e18488878b01cc0f543b18e8207ac0c3cf2707623ca20b2c1f9037d033e0678b6482bb272c2e740cf96ce14442a889dd0986130413d848d0a022da412a8165019e2cac2818b6f098a21f40ae818703f221442e08b3b166e299c42f83c501f603e42e5826304fa0a4c4188a3908361ce4272854e878b21f44ee82c30a06083420489c311760f12204c87d13ba140c28f820d1802270c3b186d70912118c335853f148206043554187898613040b2887d098a15540c380fb01d6179c40d8867081226720c3c4c309821554067827b091a2cac6fb8da90c9e1d344de856b03b20bf44df8df11c061cdc3278d1f098613040cf8efd0a4621f4288855113ba14045b4850304a23e347ee84e102ca3dec25d84c714ce3cec3c886671e26061a2b5c87d02ca1f32272c56b0f290f162448a42858704ac0978462841b01243b0418785fa18bc4df8df10c6618dc75f82551c421704717881b10c6219c4638de31b2a145c1dd8deb0b2a18146ff84bd0c16385c715832710963b3431d849d0c8a20bc32d81870b26184c3d08e0b1a1608340688192830f3afc75a85711d9226ec3d68f0b078905760b2887d14fe1f32067ca83150214045b484c3098209ec2468b6f13ba059412a84c5098e144459580cf01722ea45b380fb01f203ac3ad887d0dea0f6c1f984090bfe07e42e5800104c609f412f82930ca6096420d873902ba1ee40e640cf9b52193c3a689bd16ce076417e862f137e37c43198df71c061cdc31b864f1a3e13143ad8d950b2a12f46f68dff0e06154412a816516de130c260827b030e14444ee848d0a022da459585030eb612ec540887d0dea145c3028a8305863cec6ca8df70b0e3c4c1288a6b03b23e340808fdd09c23dec26284c71a16159c70b8e31118e0eec27284f112aa254444a88cf1362033a272cefd09c91ee6231856b840a1a0a204c4c3098209ec5b78587020212ec26284c70ad613c4434840903a6083412b44e59d7e38842f68e2b10c60c9c6f1884b0f423b342c9863b1d6a12742b88ec90c8a26ec3d6882f1e16272432d8f1f1e0e18ac78d88411e5e1f8c24c8f951f023e9c7c884e50ef518167938f290e821ee426c4503823204b423142c393ba17c412f89a6830f2a0c2808b69091a277428886ef165a22fc16189c7131e106c52181870a06108c0f481510c0a19823c8c8a9124d17c645388bb0be105963ee84c109860594320c5230bfd05965b28b67098613045b7816506ae1e4432087dd0982130c5b783570a022da44ee855302d6144432c8b2b0fae118c3e94641898613043ee850116d2131c262825516de05941ab879113ba154c0b584bb0a222cac3eb8c290a0a19041f982f1133a0f6c20780491066118a320cb6916de0d5c3ee855316562774288864102d62da43eb87d38a0a1f4c303464188c604bc0968c290fba095428f8665102e02e441186410d7520ce49284368c8317ec3204817825e04b428f86d7180201223e9c12b0fae05ac3ee82550d56000433c87390ffa05fc2e547918fba154c2c68b6e8e77382c11a8e0c82cb05945b2418998121b5a0b2c4c30982062432c816516de095425d84c5098e14443af850116d20d245b389dd0fba154c3eb8b2b0a0a118c39d81110c051cee3e9881e8c07180c355c25f106607a2231c661148612bc45a872f03d90f1678f89c91e66) (ReplayFast.packedGroup 6 0x200c1bc42cf96c63b5419782cf05a207442ec42c39656140c16185f10d1221f428f820d18021d8c36b81ed0cd61aac03e87d70e6a175c4ea8a8a8fcf27244c785930f590dde766863b093a3aac7898eb307be3b247938f290ea626cc1bb8ed48c4b36543d180bb0c5e26fc44089bd1be218cc6fb8e030e6e18dc31c8b6303b23c4c0ea81d11b520ec42ca89a907bd0dde766863b093a3aac7898eb307be3b243a083770ea5159e42b875109e73c4c19786051dc619144dd882f1e16196c78f87e68457241c44089bd1b2a1e8c05d89bf1be237dc70187371c4238ba10fc21f176208820d8c4ed0a7d023e1a4805b060a00a41fe83db11063bf42498815060e2d942708f7b16c6277475581d91e7636543d180bb0c5e26fc6858907110226f46f886331f1a3c4c7d78df71c063f7439b86370c72023c1c881b1097a37b44018e31118e20ec31e849d1c4236a471583271d663b3c3a985970b26263c07a41b19a1603d4485408f9d5636543d180bb0c5e26fc4838881137a37c43198df71c061cdc31b86391fba0f841f488150a1e13dc2708f7b16c607647c68f130a223ebc2c38b2b10d2075c2818239045606c47108da91c5e165446384bd107637b4401863d1c5612741938eb307be15c47938f290c0a26ec4d982290e46095c4e4824f011d08ae2888b2b0a062d8c27b850f0b0e3aac6ca87a3017618bc4df8907110226f46f886331bee380c39b86370c723f742708f7b03b23e347898faf013605143028e211c5e231c41d83df044f0c9c7158951097a1d3a02dc34900522d945b38b6316d20ff45cc84f70a1e0abc24983db04aa016c61184f3029615bc2738843044e1e542b087dd03f620d401d887d0325089e1f083e916d20ff415789ab16c621a40eb809b047206440b7817105be0c4414381e303f6011c113822b045207aa0c9c5510d21026e1f083e916c621a40eb82391015016e0148b69055e0ff4249825516ce016c2798b6309ce052c1fe834911d209ec3ee81fb013620d401d887d0dea064a279cb6900522d944418efd0b763b045b18eab03b23cec6ca87a3017618bc4df8d0b120e22044de8df10c6636a42ca84bd1bda1fb431b86390c7e12742708f7b1d563e347898faf100638c47ee88c710763b343a98ec91d66109619383799c4238aa02dc34916d20abc01483fd07b62d9428784f717322d8c4ee85110b0e37dc4348b2b0472016c0a584e70d2226c416f895906222a341498a431411016e7558d950f4602ec31789bf1a16241c44089bd1be218cc70187370c6e18e45b483fd16ca2e6415789ab0052220c77e85bb1d822d8c0ec8f3b1f1a3ebc7bd84e11fba10945b482af0b760ff47608eab1e2636543d180bb137e18bc7d782dd06220de47938e2100b51096421873b1c4236a44b68595078f12f46f6402980522dba14ac293052906961498a42804b2d8c41a817116c6139c21e88350f0e069401283c705d100a64ee876916ce1444014842516ce2774014807d09831f644d34425950a236446d8211903e051e3e6887c811f0b0c281857508c6159c45c8edf0b2e25bc2c9407d8ede130412f40299d5638846858907110226f46ca87a3017626fc6f88df71c061cdc71788c7107618bc31987850c722d8c4ee834901fa1da45b281d916ce3cec2888faf16d23b041fe8b9909ee16ec1578ecd135618fc77189bb0c8636a42ca84bd1bda200c71583270e9227244fd814b0ade01f44ac816f02e22a343ff802916d20abc1a487ff16c6139c2b7814b07fa168c2c3853516561d343dc89950472078c5278a1714261a44521829306220b7c1ec8047043a089c32e88630f921092014c44d00520f641f983e30422023c32e821d0d12147203ecb6309ce052c6ca87a3017618bc4df8d0b120e22044de8df10c6638843c28eab0c7216ec31f8df71c061cdc71788c710763b3477189bb0c86168c7c6807d0b462d8c2c38fdd123e052c27389b10e9901f64d8807d0e9a041c253407d9b2a1e8c05d862f137e342c4838881137a37c43198e210f0a3aac31c85bb0c7e37dc70187371c5e231c41d8ecd1dc626ec3218f0d1e263c7c325862b10820fec32d8b6309ce052c33e873b03b2165425e82af06923f7433b8467071e0d6424586250b223e9c7ca83bf093202dc30c86150b26263c30985dd0c16378c4188b6309ce052c33e856f0692113435f80c10fd601f40a34211942a284c27941478422051c0f549fb9f5e247c7ee49f189320f224edc4bd0c1500a61fe83c700520bc441a82f70099026e04d88350e5600a424949d99e4e3ca43a08772923f3e347bd84e1123d205e33288168b8b15dc2e2848a93af1854442861893ab281c25749d39d6a3b223b9c9b30ee5274633986d6939f3c6c4e5cedf13923c1a4d5cb6905020c5c18849a9897a249a4d0c73b000e12b24c9c1450825263e6fb8d0b1a3e20fc128896f8f42184c2dc8de292db3c4c70187371c5e231c41d8dff1c2a18f47668e2b1dc60c9c4dd8eb30c863b243a949519bda200a3f3c7e70e39249e1938ded124b38ac401cdf7100637fc4b6491f9e263c3441c491d9c560c9a155c1eb08260aaa459c01f0046215c0f78e15097a37b46ff489580fa177a42cc2870721210e020831d05d920fe6858d1f04a2159a41ccf1f0c9618ac41788379082196c3bdc7e31f2a3e9c2c8877a9067)))) (q (q (ReplayFast.packedGroup 6 0x20d42b148039d562da476085bb0a9d1ffe76a8ed7117222623f3c6070da905560aa86b48f5b161c22640d38076034a3cccb651b5207642bd43ef9b2a2d8c5b28da903b20fba3c6c9c9102a1eb23b9cec901491dae43e85e784aa0ce20c9c40103250eb61d683b516f106665b7858d033108c6118816c805300a42f38b6f0b1a16b41a4848304f5145620085148e47172c4be46c79c5e231a0f8cb6303e21b1c1d8471f9bda25b2355c08b0b8d179e5b385110052179c1fa8b650a122da4355898a8e0f1f2443185ec876f0edc3b946ab8982097a312c20d0a3e12e22f3c02916ca14245b48b670a8b236446d85448ac3168c1f4871e8a8b130429dc25f042114562c68481054a1a5a279c14b122512de0218524896b10041ec449f84be149c54644578b1a078c20f8798805f019c0178808889f37144de407d80fa0ba21faca8918822a121bcc7870d810d46302879e854b0d440c9422790823cbc3f184990ed5084e2b9849e8307139c4ca40a59dbe2722014c02916dd01f617a82e680532d9c5b18029047a144402189dd00fa029403e8b630052010c755821316ce3e346ca87a3017626fc3178faf057a0fac79d822b05d20bc422b834902be3afc27382550b3a193c7bd8e21081e220427089bd1be218cc3c28639044e060c6dd8fdd1b52165425e8ded0fda38bc463883b054a15cc77e8377064e2492152cecd0c763f747558f1312a221f4715832706ee3acc77e85711d9202344dd836d0c860e943a98ed711ce05e44234227842600a403e82bd07d6115c5b1804305d2139c1a4859d16ce095427689dd047a089c0cd814d0a7e292c52685e6814b023c27683490a4a0fac15a82e701ba02945b2816f0f0e1c140fd808100f223141eb80e50ce61a2443e840f020b1b8c36940a5856a0fac1a4824316c6010c11e819502fa1e1c38281fb01020f5c0728795020a0fdc0528b7885430a94330422780fa00a415e821302be193c44089bd16c62d940ec8d951b52165425e8ded07d607dc11585110692167408285130a2a12dc3d180bb137e37c402182e909ce13841fb8e211ef613ac75f82f11e763aac7c68f130c5e3ebc0ea81d103a6075c1d88587046e15941bc83031dfa0a847ee407d96c6277401480430a2216b411385ad16c62774014804304262d9c288844f0b5a2d8c4ee80290086084c5b3851111b2236c15e83eb05d213b4546807d07e9113e0478a8509da05f403e82010f0e14921fac81f134d0fbe2ca84bc86f33b5c197882d0a760c945268233076612d42274303811a171a180c1f903f6078a109c21300520aae5b482af16d208ae1a4875484272d8c4ee8029008614442d68213044f25645428a8d057a13b4292421381fa2d8c4ee802900862da45b3823d0a222d9427b822704260af418082f50606023c276850d02fa065436482e7083e110c0e983f507de2de43c6822b01be0ebc1554213844e2da4168802916ca089c5b48b9901fa2d8c021823d06920fac1fe85a305e226ac17b83190456066c0a2813f08260b0c10942d183f215143ff42c3817a01ea115c6830e0e075a113cb69056600a45b28b990d862d8a109c9ab16d22d8c0f1841f0f720a1c29a831100ce1a0c2098145033507c67938f2907620ed41d681f08327025c1c840db9c560c9c759408f9516308c547402980522dba02dc4010b960ef2014c08f00b62d8c4ee834900522d945b3851101b605bc0b8819309ce27741a48401077a03042e588350ac6265452787fa8203210479789f081b72d8c04784e702960d240148b65042610041de80c10d7e265406d827b0ac21a84080809b0f0e2672109cb6716ca00a402d808f13ba0d240c9c19316ce016c4ee85110425064e43e86890ade2d8c13d852d0fba07ec4d3883500fa00ec0c94213965621f434482c301a2236446d88f5103e269c44d408f811e3afc2708f7b00b62d8c4ee83491d5600a45b281d916ce3cec6ca87a3017618bc4df8d0b120e22044de8df10c663e342888faf1bee380c7ee87370c6e18e435582bd056a084c0b78e210f0e36a471781fb0b2a231c25e883b1bda200c715832706ee3bf435480850bae0b0a109c2bb056a3aac6ca87a3017618bc4df8d0b120e22044de8df10c6637dc70187370c6e18e47ee84e11ef60d2479d8f8d16c63ebc11588c71076084c15d83490ae60b447558d950f4602ec31789bf1a16241c44089bd1be218cc6fb8e030e6e18dc31c822b118e20ec766863b057a0ad47ee84e106922d8c0ec8f3b1f1a3c4c2888faf1656140c1618401077a38842e5813f059e3b8c4dd86430ea63b24759822685a309ec354825b0a59084e77e8377064e084c7d78f8d1e763dec2708fdd1d5636543d180bb0c5e26fc4838881137a37c43198df71c061cdc31b86390456231c41d8377064e3b3431d849d16c61444595850309e6388471588b30e9d084e13d82d108020ef471080c10b961894715825b027e14b4405820b04260de2355ceab1b2a1e8c05d862f137e342c4838881137a37c43198df71c061cdc31b86391fba023c75f84e11ef6016c1a4802916c62d940ec8f3b1f1a3c4c7d78e211b5238bc2ca88c7097a20ec6f688031d9a38ac31d83271d660ddc2b88ec91dfa26ec1f186430e4626743f345d78b961faa1bcce0b1bc62452168cd0b120e22044de8d9516c6347c12883b91bda) (q (ReplayFast.packedGroup 6 0x19c43e144258ade1552019c9dd00662dba16fc2bb05bd00ce019866e87ab0d2402d43c98e6a1e2a193c3490969053e43e814e82fb2d8c0b7817c82730304048c091112900ce5b380290066144409c8b67005200cc45f851111b623641934139827214440478b3b079104e6263813887932a5c54986ef117e2ca43c589a5098e0c9c28187351492280c502846f0c06118c4b984290cb219a42f4836f936a20845bd4355936e1742193cb29146d099e0b8816f03c501f63d0859280672d8c5b4803307d60abc17882fb00fa09541ea407d96c600cc0218b6907d601f427082af05e20c5c3c485bb16ca13dc2878ec11b2a1e8c05d862f137e099c4de8df10c663aac7c680290b6e3ebc1938b6900660abc1aa803300522d9c5b1804307d6287c3e48b290a22154c43e867102ba097c45e8a43148e19ec2f6886506de295424443279bc61cec6f587ed0c6e18e431f81ad0c9e0fbc3048e151c62231c41d8ecd1dc626ec3218327055e0d562d6822a864f3f746f1879d1bee182a113cf331e36089a0d6c2af07d624f45f3891082732a14377825e80672d9c344851116ce00cc0478a97152600a437784ed1d822da42dd8eab1b2a1e8c05d862f137e099c4de8df10c66342c48383ef1bda1fb431b86390c7e2d9427b850f16c63ebc09c8de30ac218245288e151c62231c41d8ecd1dc626ec3218327167616b44c584c71dfa3f742708f8d0b6e10947bd8a13141212cc43688d11332265c1b7872f0e6a1d9442f81ed035a07a2193c511006600a4377846515090b7e0b885dc835b17d40cb413980522d9c2888033011e13b45b482af121a2a5c3778b630ca2097c5428b3b08de2344397899a80672d9c0198688808b0abc20281a880673b045b485bb1d5636543d180bb0c5e26fc13389bd1be218cc685890707de37b43f686370c7218fc51489511c62231c41d8ecd1dc626ec3218b651b522d9c01485111f5e131c01985ad1fba2ca42708b690b763b047558e31118e20ec7668ee313760abc68584f70a1e2e645b181d91f1a16dc6ca887d04a228bc0228d1f141a3bf42128f7b0352060c52788d114861ce43978735052622dc45e83110a3e07a40ff8137032e206c34882df133a10b40b7813880673ebc2888d95005216dc5b38b6316ca36a46858a291bc6099c4de890707de37b44a88b690b763b0475587a3017626fc6f887ed1c62231c41d8ecd1dc626ec31786330c6e18e431f8643098e3f7428784f700662a34500856114a22a5c549851d165213847c6887d0ce205746fb860b0c223dec5098a090d22234452185fb0e5e1cd445b88bd0a3e07a40cb813b10be1b641b789c109661e5c4c5823b0fe21de209cc1f9027106a621e843b0b960f441aa842d02e21afa022cf3b1fba378c5b48977064e1d244e48f0d0a42191c799884107f60f24378849909ce3cbc2b08a511bee2da42dd8ec11d56167c2c988031e12388430f4033898e2ca412f81a9035a2ca4263825f117a290c5278a4b0e5e00045b1895918463f742708de316d20abc0ec8f8d0b6e36547d7887d0a3e05742ba80330af61f7441e87f1032e37dc70680450c1618443ce8f7b05da06540a5856f03060c5c21e86bf0d06172c21685308af719c443e8a4716521fd4409886b14a60dbc52a4575965221f40ae8a4b0a3e19c42ba84e116d20abc6858f8d0b6e347c50d86d70af627043ce856114a218447bd8a0b14a6065c4a78149180a25ca52ac9c11321294e435885f091129467058e0d046e08b43a6479d96d2139c2758b931ef618447058e0d046e08b43ce4a2996ce1c763448b6710fa23aa212cf3b16d216ec7608eab1c62231c41d8ecd1dc626ec7858647105e196c38e8fa71f2a1f8c4208f330a4227242128748906f0d24391843b04c5184679d8611064e1d244e48f0d0c8e1d7c4178f33106d266e157899b0dba1b6c51489fd07c60c7c178475f9e423c243af8802946f131c44d446596ce00a4263825e87ab11941ea456b85ba15aa517c40f080a286a516c3491131285619e898e8967285450984b292e710a4330865912e5262e157898a93fb10a433089fd03d90ade19e82b694532c4c436458f8b1e0c9a475c7c911d5289e2b788350aa913165b488bf0989287e2888a8514020af41744a1b8ce22ca402486d3029e19844688a430e5e22dc28f498b867a0f8c49d45219e42262c78341898a3e062429047338ade1cca378cf8d1ef613843784a19897a18223bdcf8d09c2282432d8f7b0ef5283e41a8182941b0cf442e4a0189da227c4ee49fd916e27ee45485ee841323f4104853293e3099c4de4881910226f23b6c76d1822257a383cee113910506344887d0e0d026612a87050b8202640a049d596ca36a40ec8978805f00bc1cd49a98662263e1f183d89317220c77e496f850a156a396c2910e59249620982f081bb037417349219dfa0dda48fc40d05492456755832186420942489c05d0d8523a644888508fef075403547f591d217b20ddc71b0fee1fd40dd48eb90c61c1c474cc230b81223644681e891cf2dbc1a488e88c27184c2c946fb8df6066c0a68a1c91731ce4520454d916a15321dccd0b1b2a2d8c68f8251077122ce01d82ec8be704c4095812f0be5226620088ea8283206c0a04847877e3e5235ac2e90bf61ad23e5ced512423b5a309c9db0c2501463e580509063) (ReplayFast.packedGroup 6 0x2dbc488835713ba2da475586390d123cec75f8f131f5e3e3427080db057a06d446d881f1fba05ac42f886b1c421b1c41d81a905be13bc3f880c11dfa0ddc7bd81a5106a1c620d4cb6303b2365468589070b62113c3d180bb1be2380c39b8e210d8e20ec12686330c723b3431d85111a3e0ee41288951123a3acc2b88ec90c8610243a882a282d71a2424440db9bee2d8c5b281d91b2a041468589070b62113c5148de31bd637fc3d180bb1be2380c39b824d0c6614445b380cf16de24441ab89dd16d23aac31c86891e763afc7898faf011e3f740d485111fba0d5c4ee808f09c23e345b181d91b2a342c48385b1089e37ac3d180bb1be2380c39b824d0c663aac31c8f3b1e263ebc15d816b10be388406d87510e5e140c595871304f61f2c4b68f7b106a07ec1bd40db96c607646ca85b1089e1e8c05d8df11c061cdc363883b049a18cc31c8ecd0c760aec15a8fdd09c23e343448f3b0a2219e427783d5018205bc0fc813f0caa0b3c7bd8ee30c860fbc06d416b856a3f742708511109a3e345b181d91b2a342c48385b1089e37ac6ff87a3017637c47018737049a18cc75586391e760d5c4ee8f131c421b1c41d8ecd0c7605ac3a885031c2a2cac48e827b1d6615c47648643095a0f540fc843d0fa6231a256cb6303b2365448385b1089e1e8c05d8df11c061cdc71086c7107637ac6ff8e15123a3acc2b88d1f04a20a8a0b5ceab16c607646ca8d0b120e16c422787a3017637c470187371c421b1c41d82bb056a3f747c68dff049a18cc31c86891e7605ac27783d5018205bc0fc813f0caa0b3c7bd896d06ee12b477e8957129a05520d4c6b510be3884363883b1d9a18ec3fe8fdd09c23e3479d87f11dfa06a41bb47fd9a3e0ee433c825112a2182c3a8891d12463acc2cb85710c860a8e6d482a28d6b3f74270884d1f1a2d8c0ec8d951a16241c2d8844f1bd637fc3d180bb1be2380c39b824d0c663aac31c86891e760d5c4ee86b51dfa3884363883b06ee3dec50481a502d621f439785530fba0dea204c87d109a23ac31288f50812059c51f87350a091c66527818283533dec50481a5880206a413d86a11656069441b46b592ae25341f186b48cf32a5c42688eb10fa270c20488170c4a1c4c4748a4303da059c0d9860303d105ae475887d0a3e30042a988170c4a065c0b587d70ffa07b440085f50cf207a22f9c1190e3217ca38fcf7b0e3d21364ee8566861f17ec2ba82d5061e2382424cb290d1e1e6c426884911361cd44c088068203200c080493d8d12167a44cc92f1256108c09ac87d026904165b38b6516de24441ab8b6300860fac25b82b5113221f411e817d0f0e1c1434481fb01020ef403c80e5081e19cc082491196de00ca486c7a10e6a108a475c87d04191d4e41481ea81b7036c3a948e993c61cd452048df925624bc59488bf11350f0e79983c28c9b2104326483f9dc6190a3b0c72f149606221c3cd0b1a3e20fc12889230b7201f214cc38705310a8e4bc82a30e0e1d823d5ceb50ae23b2432187ab0f39235e5b7842f0b1a11323d5c7ab0e0d23460e8880a918f3dec77e8376918b0b043dc42f5855e0bd41f582f091670fac4ce42099e520ed4104489f822e136244ac3eb0d3d036e764895101b50ace15988b2844f3dec33d8f1f0c9220bc113477396d23b042dd87728bd319642f441ef9c321cdc3c781ee871f12b4001873a86b30e3c1ac486d938e286a432c237124520f633586cc8067033c01948339e5e0fe23f5c84b1d991ece20f87ea8ec31afc05b88328e37229c3d9470385721c0a2f9c7c90e361fba1e1c84107f604021bfc37f0785159e3b085f286ef3b3431d849d06ee24742b38e1483df07bc2274469866a11a2210c58d12e2108209ac671138e04d43294839833e2fbc3e9482197de15521eec2af07b9146e4f3851a81bb138c06e481984a61652409cecd0ff73b8c33d47f1867a15161f1899c806700cc2418545006606623e9c33d08d11c561578a0d07c61c523e1c573011a0882393c9e90fae1c3439388d28a8b130c2a247a1965222fc458479d8d7e20e23cacf211e6507ce6dd81f31b7901f66f18df700f91bfe59386fe8f0b16142b285568a8b2d9c01480330a8a2d942848b69098e06da2a2c5110b5a0fd45b3854500662da42848b648e97235c1148780836f1dbc0db825e898f1a3426342fb855e0bec1e082f0846f382c706823712cd11ce21781830ade11cc2ab42279e0e089a3a4c3fd09251c8621683bc8e2b0bec17845e983da10a42f440998fba0262301c68f021a180a378c2550fba214231bc111022a20621ddc63707751bbe3c283ba8c7318dc31c44678f0a18e21c7c467071d0dfe233837e8c8726ec32146bf93763c3233dc9bb1e150bf617e89be817702ec4df46519c62231a317cdc713790dee4ff837a8c233034390430387ce0c0a2fcc8e916cd08461088b668be30a343fd45dd8eb617e22a6c54d16d117463ca8b6e8427084c5b7459f91d62d9a2c9c9e10be1146e495851a8af726c45b14323821a0c8a2bac2bd11bd05060a08b6680a3278c028456189d615822a9c7f516cd02d605a88c48a6313b444f44ab8fae278c39a84aa85b7017416d42e5829a0b9205bc0b70e9504067838f211e66187408045218e561f4a25ac73508c90bd617a82fb0b3912ce19e83e70e29122643e87f488cb))) (q (q (ReplayFast.packedGroup 6 0x1cc43ff80a4820b13b427089dd0a222da44268f8d1d5600a45b384c3122238845b18b6503b236543d18da91b62113c6fb80bb1be2380c39b86c71076093431984671d7e3b3431d8f130b463cec7d783570b5a03f450487930296342c2bd890707de2544305891d1d6615c4764864302023b5476b8329065a20b41928513046e161c28c8923052e185438386bf1e3e192c315884107f6196c33b83590e4a16447d38f95077e126405b83211a3e100408285f10529041606f82a5004a060a080cb63014a1afc78f864b0c5621041fd865b0cee0d6439285911f4e3e541df8499016e186430a89230ea2215c0f88f2f1e361a2428f8f071dfa255c4a688cc81b3248c0528329046d033e4fa8a84808b15943d640339486306451f40298a222d9c5b18b6503b237dc6ca87a3017609345b780cf1f5e011406c80290b6e060415e803306ae24ac4978fdd1e76097c0d185091732143c06d8b291d823aac38a84e70b7613ac1c182f514023bf47bd85b1089e21246f881051c0618cc202899d0e6e0fcc16e83e10c720c4431f8e2105261274363889b10760fbc09b8ecd12a21efc771891d1bc619ec75982370c16191c3b98923105e04020d1c02916de0604019892f12562d9c5b488db0a0a207c07bcb290969014641d88128053033c0228b6f16ce2d8c5b281d91bee36543d180bb049a3c4c014835700a214242878f8d03020af407b8b6309ce011207bc22b07fa342c1ed89070b62113c6f88e030c661cdc0d28e2103461b1c6ff83bb16c6388407b8f3b09c227747bd84ed01b23ebc3f883e11dfa08dc7558fdd1c2a20ec48e83df1e4e3ca43a08187128a251c1da83ad0d06233c512809b149e1eec0d581ba834b0af427689dd045637dc1ab83fd07b60fcc34481a910fa1f24431865d0b921b3c58986dd0f2206920d4cde307722d8c0ec8d951a16241c2d8844f0f4602ec6f88e030e6e093431989510ca20eec1fe8f3b0a12143c1ab80d91f5e16ec42e8efd1d5620ec31e849d035106ee114816c834b17cc0f6405196de033c0228faf16c62d940ec8df71b2a1e8c05d824d16d23afc0c082bd1e763aac2738f7b1fba014416f815f0fe238846858efd120e16c42278df11c0618cc39b84670d8e20ec0d18dff03763e34270837680a3033c5b7802906ae2d8c0228b690302139c4ee851116ce13b40da88db1fba3dec40f8ebf1f5e2d940ec8df71b2a347c12985b1089e1384028816710fa06d446d881f0d9606340d2816710fa1a24288884d0c49014612f81e9093e01444508b370e1a06946f18eab1b2a1e8c05d824d1be218cc70187370c7221f43448f3b057a14447c6884d037a21f434482bd0b9e16720dec3b90812173c4a8860b0b660f6c328896507c620ec49041bb8a2a06620d1cded07dd063652681a30a7d06060678511008a13b45b38151811e2772082cb2913ba21f450d897b113628e4521813b0ec1036e46d88de808b14445b38911008a24ac067892f04be3cec7ee8c390b6e2d8c5b281d91b2a041468589070b62113c6fb87a3017637c47018737049a18cc5b783571f5e26144c1897f13ba036c28484f70a1e226c51c8a430d1e0fbc39789511d561c5432885610b760abc31c8efd1076294431e893b093a0fcc0a888db026e3b043df8ecd1c42378c771891d0c1619ec75989230c8e1dcc401875f07850546525868f011e0fd454b8a03140a2cec29e846f0cb207b42fa825d032e054410b8a5281b7033c5b78911008a04142888b6716d2036c46d88df0349036e4ee8b690d1225fc4c38983130a24ac497825f011e0fd42f285b515262a5c59d815101b606642178447088a0f5444c887510fa1b6c3eb8611031a07b44038b09030206f206dc90d134a118c099846f0cb2065c35d89b514a501165b18b6503b236540828d0b120e16c42278df70f4602ec6f88e030e6e09343198b6f12220d5c0678faf16ce036c27b850f07fa13840228ec11d56158434485bb055e18e4528863f037606d479d8715077a24ec77e83f3093a0a8c6f1898d0f7e04dc18741bb808a3b045b18b6503b236540828d0b120e16c42278df70f4602ec6f88e030e6e09343198eab0c72036c2dd863f09ee143c5b7856114a20abc2888b670d123f7428484e11f1a0ff4067891106ae27747d7808f1e761c541de893b1dfa0fcc24e8e210546378c3e48b1310c619744c6859f03761fbc1f78a170e3d0a8e7108b6303b2365468589070b62113c3d180bb1be2380c39b824d0c6618e42dd8fdd0a123e3428784f71e2637ac0d4896d05be03047bd8a27106a07e4290404596ca036c28484e11f1a143c27b80cf16de24441ab8f1316c607646ca81051a16241c2d8844f1bee1e8c05d8df11c061cdc12686331f5e2d9c18282ff060e2054344884312760bb479d8eab0e2a0fcc1f083e90bf618e477e82370f7e378c6f58dff1c2a194441d863d093a3f7471081a9123a0a8c1ef8f7b008a1a8441b42a39e4e3ca43a08187076225241db83ad0d06123411c8229048e1be20d4cb6303b2365468589070b62113c3d180bb1be2380c39b83e907c208dc6f58dff1c2a194441d8e21123a3acc2b88fdd1a3e0ee4128860b1246165c15140db81b60696241819881b737dc5b18b6503b236540828d0b120e16c42278a291bc637ac6ff87a3017637c47018737049a18cc2888b67019e) (ReplayFast.packedGroup 6 0x1942012cb6501a600a42d58faf1c42168c48883570b5a00ec0948de31bee03f45b380b70ede1dc42118fdd1e2600947bd84e11b2a1e8c05d8def1c062d8c0ec8da91b62113c39b824d0c661b1c1dd85091f1a13dc79d82bd070616ec1f7860b12a22474425863d0b763aac75985710c861e743b980a505fe165c178892307c208da018c827115a08d2012cb65005200ec094891106ae034c1fe8b63016e05d45b3876f0ee2108c0da825f040200947608df71b2a1e8c05d8de31bde380c0ec8da91b62113c39b824d0c66388436383bb1e263f745cc8f3b057a0e0c2dd84e713560fbc31f86c90e76182c4a88923123a3ad442585710ee6190c35f8f1f0c9618ac42083fb006100965b1814b09ee0af407e82ff060e0bc4012809b01be060a05bc0d307fa2d9428484f7173200a42d58faf1c42168c48883570b5a00ec79d8d950f4602ec12681291bc637bc3198df71c060af407e851116c6076405b85b701b626144c18fdd1d823aac1c185bb13ba28044d584670b6218fc5468a4314a207bc22783ef0d8e182c4a8883b124624747668eb51dc61dcc32186bf0ebe191c799884107f61dea05bc0d316ca14247c684f7005216ac7d78e210b4624441ab85ad00763cec6ca87a3017609340948de31bde18cc6fb8e03057a03f45b181d91e26035c5b28029007624440da812901a603645b1814b0ade0ff427b8b990b4616b415e80fd140226ac42180b703fe04f4168851d100a13cc0f5822f04521d3206bcf7b13ba13842988a511d5638641c185bb08ce1b1c2d8883b089e18f46f58dff1c2a247475985710c8604040da80d682031dcc3ce8fdc81b316b406bc8db0421034e5b38b6316ca04a44888357005216ac01d8b6901ae05d446d876f084606d412f820101b2040443e80fd0b46034c5dc8eab1c4237dc6ca87a30176378c6f78e0303b236a46d8844f0e6e1b1c41d824d0c66119c75f8ecd0c7604dc1f78951123a3acc2b886431d923c4c7ee816708a629a453c881f1f5e16b479d82bd091e120c365826302ca0634082815107d61b0c382805d02820f620a8c387135e185409587910e0e13644aa8efd044d0506207816882032ee416f851502ca041206cc511005216ac01d891106ae04dc1f78eab1c4237dc6ca87a3017604a46f18def1c062d8c5b281d91b5236c422787370d8e20ec126863308ce3afc766863b0b4616b479d80fd01b23e3401485ab00762da47558e211bee36543d180bb0252378c6f78e0316c62d940ec851116ce035c6d48db1089e1cdc363883b049a18cc2338ebf1d9a18ec48888db0ede108c7898fdd036a097c1008a7902ea3ebc2d185ad1e7603f427387930296342c0128907132a0fbc527884d09c2182c4a8891d1d6615c4764864302023b5c472803281b33dec3058951123a036209bc2bd04a6241c68f8d0b020f02e420083eb07b103665b48eab1d6615c43218ebf1d923ebc7c680db09c23c4c7ee80d90f3a0cb405240d7805200ec5b488db122202de0da85ad042100ee488802901fa14445b38b6316ca07646fb8d950f4602ec1268b6f0b5a0d5c01d85010a1213dc7d78f8d1fba203c0948de31bde380c3198f3b0b46388475585bb024e2774157846714a22a141c18e1902ea1dc42d883ef0d8e108c22789510c1620ec789891d124618f475985970ae2029432186bf1e3e192c315884107f600c47bd84e10f3900c678982af16c60bec2d185091f1a14047d784f70b5a03f42b7814b0af61d340838587094e196c33b83590e4a16447d38f95077e126405b880305fe0c1c15980df07220e6c168818301d20094018821e807724445b780290b5a14445b38b6316ca3afc2618faf07ea3cec0ba876f0ee2108c06b803b025300a45b780dc8077378c01d812789da054201dcb65005224441ab8e2116c607646ca87a31b5236c422781271a16241c1f78951123a120c75580291c422d8c5b281d91b2a1e8c6d8844f1bee02ec6f88e030e6e1b1c41d824d0c66119c766863b1d6615c43218ec912220d5c0938d0b01fa168c0698f7b0b1a13d45dc8fdd0b5a059409483cb078210041fb82e91a3e0e1c11b803b0c2a245408287071e1207ec35f8f210426192c77e813682533aac7598ec916c607646ca87a31b62113c05d8df11c061cdc363883b0ae22ee45b1816501a6163427a8eab091e11dc1cd812916c607646ca87a31b62113c05d8df11c061cdc363883b049a18cc2338ecd0c76190c2c68f131fba07ec0c982130f0a0e1c77e86150e0e089c79488fd03e20eb40eb8145037504a63c381050076065409482ec826f20bc430412983a200ba06cc6430f5603643ce41278b1a2d8c02183eb047a12dc0be819505ce14341e783cb0f0e00bc0fd807b0dd1034e5dc8b6309ce10bc239814b02ca060c0fd857b020a1e1c24d80d2820b0de40f140d79d562dbc014851116ce130c4888b691c422d8c5b281d91b2a1e8c2d683f51b5236c42278df7017637c470187370d8e20ec126863308ce3afc766863b0ede1dc42118f1302ea3cec7ee8faf06ae3e344ee84e1011e13b406b802901bb16b40a040d79bc604147bd81370d9203f45b18511008612dc1f5823d02fa06541e782e701ba1e1c0e98513016a02040fd807b0a32039409486e301ae049a09bcd0b120e0fbc4a8860b123a3acc3d585711d92248c321879d0ea2)) (q (ReplayFast.packedGroup 6 0x8f439d803d03f9107e0f1841f10b1156e20783490cf109f613e877d018e156a2cac9070b291a8633889c70db11a1e2d185a716f1174e16f87208a971cac25185d284b737dc3f9409d813a15042a5825b13e218ac1f789071a160044006864a84b7152c2a081fb04b61a8434388808d43152c2a0862b07de1a1e4838d0b04a622cc68f46859bc637ac7108df71bfe24744d08e148cff0a4c0194679859216720fecb631c161e3c0fe86848cbb36c42274653912220f40f4464b8f0e18de1f582328c57388449346258e560dea244cb690042008c312447f96ce122203ace031c31009e5b482910b1a0134013406596de0cd423f402b80ca01d41cb4027888e1a5c0158027061114663e385188c4b0ff42054619910a0292308c26303d9054e0a981cc83632d8c3a0818713b21a0c020880b0bb605340d8460380ba0af414883fd0a1223fc18442b39b522d945b18d950565120e4fa85110906290a2fcc02516d5012602485f58cc200ca22aca9908a917ce14386c48bc709a4082420d94962934106416196d204ac30381610bc517a659b886b06a9179e397850d949a277451e41bb96d2104c28481bb0a19179624b889a8bab143c13845cf828a2492059cb6b1052022c03680b28b9313b454c86c885d313b41bc82e88b6b2dac046857307a1168637089c10da5167e13782f082bb2c8c4438aad02b90ace0ec82b288172da4157840a805702ac01581e289af135c28084d287872d940ea83c284e72dac19882728b1f0ff42e78b688b0b0ff41ed44d18ade1ed2236c56d04ea293c236438384ee09d451242618a222abc130417996ce1d6c268408996d602241c1416182f21b440b081ec8287050c00b83010ade20122b8c9c7013514c641a81e3083e148613587b88a372da41dc84bf099114663a28961037913265578505151509e6264800304f1145620089a88a270cf45b5450d8efe07aa06bc12901ae2d8a281cb6b06620e1a24cc499094a3cba27ac8d90a3513ce5b788210a5913be5b7843f0b560662154c05d0f49016e154805a89b704bc08b812d0bd10bf617e8dbb01761e8c6ca8d93177e36f216ac5fb05a9077e0ef8b62820b0aa408242fb84be0bea09bc13716dd131e5138b6e884310845b744c584aa1222261c1110c050ee608683b8870f0e1c5b541e783f6079a022c04516dd035e15880d6824f137c093403b80762da225ec7d316dd12d641c8b6e88d311a45b744ad8f0a2dba253c81d16cd128e16385d4806320ac018449b8ed2179a24bc92f098d09e613c8f26891b0f8c33f447781160cb223ac5ab05721fc2239c01d003206f2235c023003e06f209ac13503d10e865b5826f0742214a023c04700b2087a232c68716c511663ee85230aa90f461e88b6a82ab219c0aa445396d21cb41488312887b2c245878b7a884b1444546440b88260c465b4831117320c4a132c2650ef9102630d834684f33ca43a08278838f075c0e343df82e62d8a1e8c26906c50f065b482c507810f0e02781c68783140444743b996d22abc26243b5927a2d9a0d4c40503510cde19b8a88875b2eec0e243a584aa0f621c3c08b07070e941b3437b87ce243a1bcca9900862d8a185cb690a12015c18588a286ef104c113808b043d0d9614988bf072909fe132827e868f3cc424c4239847a21ba036c06d061d088e11c8222868309bc48b430b97aa0c2a19bcc45150d0cb65b587d506c90c3e5b580750faa0c3a05bc62916ca36a46d880b6864b37ac70287368643007c00c809508720e5a187c07500da0d92182c25507a10bee282865285eb0ff4176c29100cd024e04981e285bb28ac7c640df8cc2037c30386d08413082479341e7801a0d1404285de837b36ec6de8b6503ce06f215fcb69117e271c2da42b3920e18a46d8844f0b2a12f44a88de31bee163a152c14b0f5d04a63ad886702521a2440e42a39006186a150c1e306021fa404842979152246214ac3eb0e0a1a7a145c6fd066d0a0e1a388c484c72a644ee822e84bb127432240d38b42034a113c317063a089a121c24904e108d61418317062908ce38283d2845f1c5c526853e844f06043a542178e76248a0d9c9e10e3504a60948b6e826f0c042124129953204dc3b483490eae04a4162843f10ce1d2412a8437086a0ff41ed83f3113a19844fa850103de14fc38b871103da21f426088670eb629fc53781010c6e21140f48b2b0646290c149860e826f1da41a4875702520b1421f874904aa10d41fe83db07e622744fa8a9910ce10dc33081ef0a7e04dc3ba85f710fa1704080881f108a06cc5958a6f148504de4a9894b08b104a6162876907fa0d243ab874907b609541f98867086e22744338255069204dc0948523153227740f74211903e11920efc68910ce11d40ef41ef8cc2288c3c8846a83bf219c39f41bd83be07aa0ddc04f061906ae08e812303d506a62e583d8834b1c141ec41a383d6104c0278314830308cc11781ea82d307e415f40b7816e1ddc22741658b0a055c251849682a30cb44324141920a2404019413d8de611bc32c882280f307ec03c41378ade10d434488670b5604a62aa887d0fba154a080c7dd0b8103f640f85f881bf291c52482a081b7162c20540d980ba015c36640d789be0d02069c4db048502de2d8874f0c5d026e43e828a8077013c18e8260804b00945b740299c2a) (ReplayFast.packedGroup 6 0x1f8c32f47918fc63e5a3a6cf211e69192678f86488c673c7c79a424d849a18ca33bcfdd0ced12a67ee84a88e4b3f7439244bf897e1d3226bc00d0f6502ce00b84d680c3018403480b28487169c121476190fe1e422aec55d16dd18263b08b6a846b0abc11a4443869e110a1a0c449068112262448b688bc7178c30445f3855a17ca1f7c8db07dd1a863b4888a8bc716c42f1450b90fa1a24350444f8102142a029c053089d1efe4ee8a93154e023a3dcc49d0c8d186630c8f0685e7139c17947a5855e263a350c6070dba1a822cfc3e30b3d146628c89228e8b1d143e387a48f6b2c643cb43e987d2168c1ed415382de054a3d7c9dd0b35025e06080968a4b0ad429247ad8602155a218cb6f069210c418084cc8ebf104c3af81ea8a4b010c273826b0a49122614084888ca721f4329445187fa1142368c40f0da11bee4b486fa8baf3ad476485d68c6b2da428486348263008c01088ca822f045c08c872c825f04bc098872c8f57006400d88ca8f4f3aac33d47a5915a06f22a3cb6b03f20d142a3479d96d63bfc252891a8f232cec43d4219954e2a4c10c42e984d20ba23c6caaf011d1e1613a8f7a89f713ec21f84768f07275430d477f955e269223bc17308ed1b9637286d289a7134c5b441c980ba1ce40e44711852617d22c0c55b1e0d0b566d88710829316044718574826704cc0a482d480df01bc5b5462f897e18ba347c68f0d1a149a35ac0a50d7d162638284b287330ae41cc440d880a1ad21a1c343035101be1f1827500de1034203c02d10120bc2121c589080e090a037c2750ada01ba33dceb30cf518be557862e878f0f1c50c41b78ede125c21181b68abb1634217855c8cf71ba433d415383a2054a2a2c3310a8917fe2e585148bc32cac41a855c85ab0b6c2ff82d4881b2dac13a856d0bc10c2e5b48291081a0c2a3bec57304610e6615e82af112e2a12056c0ad018e0e62267c9f512b2133c542477b8b761fea3bacde30e310bce13a82f28ee716dc7898f1a8ec302343d3439d88720cc41ce475f83aa013c035407580ea378c192475796de163446046c19d661b023a7cb6f060212d2158c43505610e661c98be507311d360f4825f11411c5638a8b6a812f025c2b445979d6a165a3a5c87d112508d62848057080a08d239fc2b911651cde5b1817309be1b2223bc4df08ed0bb62c682ec8e5b1ffc2dd8b688a3314644ed467b8ff619ec4b18ec88c5f141444445b18b6218bc6d48594875b0eb45b2472b81ca1a2437189ac82c7058c24844558ed216ac22a47218eb61c7e3c98b648e37248c0de89da8e33286438bc6310c9d1c561f386808e27347c12885ae8e23113c3bb82528e1b0ff415789a8875f276c3bb860a87531a0c4b7868307520ebc0eb47078b1a0a4448f46fd96de163410946f98476268c4cf81ec8de716544ed46319bee276a129c2530c5e36a440c46158bc60f1c30a8d92846718c411940538b72014a33dcee50cf51afe77286be8c873b9432140dd90960372374c84b1d9d1b6e41d80dc8d8320ec76746519c2e1942327ce1712390bf617e8dee817702ec6f74629817637c2126c0bb049918263c186088c171e0c30545e38f0637b22d8c9070b6114c6483862884a7094c2d843b782560edc4fd423184622daa26bc0150bc5110e00a86c08683132c1a0416182320582158c2b109ad1046221853084e310441384521855a1482261c8dd16dd0fbe08784c286970d2c1f7415d967605720a1c00f02850ee608783b8836724ac0d940b78c9e02da31acb69055e09f2119c63304661bba233c46705fa36a2191c8db064516e612986288647183419144679c4218d423340759bee16e403a45f3866617ca31acdf7049a18d431985b91bc637ba1efc12907bd1b3e0eb85da8d831a5c36046bb816a1e1a0f3c01303cd1ad61578a148bab02342b98684882b281c3ae4249849210542ea468583f21ec2219c2b90865096e11c823d028a07ac085825a8cf32a542df463d8b16075a138c2490b16169c138463b857a0fac19343a196d60cc41d0414f9122053a315c53d0c4b0fcc1ed461583b22d922ebc7730f1a02922adc0a50e0e258c30a454b811a027a153c2a716d5151e5b582a70601134e284827c899b2dbc2b788d6892327742a34219948e086223bc2b90b56134a1f7c0150026175a1e0c51100ba242413e43ad875a070a1dacec116d216ec31f43418896133439142a787e216d213ecb6907fa0a9a12dc03d01c9042608488aa815f2da41e082c5080a015c0578490803b00741a04233864a1b1a118c43908ee07aa0d8cf271e521d041d887bb000606c206dc50f01b507f642f886b16f505a6223816881c707440a2823081c30f9c11940dd8c7618f44b18ecc813b16ac2ad4037806e347c12988810c560fba01bcb630fba2d944f8862b16ce07e41f7868910fa241c685803702e21a741808769002a1e1c070403781ba2da44f8862b07de241c6858b6710fa1a240fc8b65013a2d8c0fd8e211bee24741da8de31bd637fc70a87510cf2007400386850a3e181c3c3803701c20c0421685370d4209f2070c0b912f903764f8862b07de241c6858b6710fa1a240fc8b65013a2d8c3ee80b9080a128c180842d1c42005400082c1121e189448e854b01c603845b585ad0a6e03743bc825f092e1a746f1827d1bd607f412d467996c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c2708efd0f4e1274445c8650f0b3bf42eb8f1b0e9a04b41e0c841108e0f022d7ca291bc62d945b181d91a16365448585310176347c1288053064a178c4078ebf1d5623b440a853b1e26138479d8e21049a21943a3883d0c862224252857307c61dd442083fb0cb61afc32f879f06b23c6c39285af0cfa153c49487850d55222677e85d71e361d34096887a910f1fec3f746479e26129432385bb0c8904ce0c48133032d21ee420887a8e2736a4389412d9dfa04b2442cd0b0cba36a230cc4f70629144e3ff861885473c4c3cf8347030e0a8a037c51300dd1fde18e80410fed1f2642087c88ba7004c06085d291031e7c3e44585869216123f7cf7b0f721fba2c0c9cb0e52160243dc3fb0d7d21e659588b88c8f3afc323886f9d561d1a41ecebf13a61c9a3f6c7c70fd91fbe41787ee8a431f1c7bd84e10ffa1482355c7ab0d56232a2c0c8411e360fec2c0458390821d1c1fd89cb1e3616063cf86be8a4319f4313858288bf165c2c0443b88760d3c290445d88ba117c2aa47c98f220efc3e446158c2a230c32147ef8e52210436c412d904204b43f745d79d7e175a410cefd16d61e7c44f87ee8c33186c30c47ef9d7e1fbc5b445938a0a164a3a1c7b30f221d0a36ccf7b0db1161615785848c33188c3e3867c8c07186437445ef9396180c41d85ee8e4f3aac2ad460f9d5616ba1e0c3fb07810c4e35a89cb0c0620ec18945c5894a1852105c20b09e5160e2c18fa30b8a0d622cccfa30b31180e25287b887db0abc44e83fd07da0f6a2f7c82f0cb620821e0c6630f9104d6338887d0b42125c27a89c7135a1d842b886df0c060f0448188f3026a023c3938797135e10a44548a610bdd11865b3887d09ea11843078838862720bc420883c808f14241fe82af05220c4c02a8227008e1a5a432cb651b52219235fc8470cc6197c1ac86be90cb076403e483f9e361d3442084e1107b24a4418c7b30e8712a433e87d286a324a4331865f06b21c9433e85910e860d4439e48218cbe21041bf89290fdb19f439246e99e361d3442086d992521ff432f837f0d7f1c94270867c8d4f20f45b7468f80220054418465d8a6219745b242d596ca16e416a45919f5216422cccfa90b3112a67d384a88cfb3e9c2c846279f02189a33bceb50dd117167d785c48cbf3ebc33b45839f5e160a324c83f0c91190e3218648893b12743244645907e1912323c6430c8918a641f86468c2b190c323455b8ab61afa2d7c55b1e1102960528f0886e319f45b1424d849a0dc225fc81f097d141e3488b66875f0ebc5b242438a0e090a0a9c15316c9110e0088442849b014c30a40299bc6342c2988d1f04a2014c3148da90b5e18543f68b6516d20934239853b1c46142c01444818b5a2d9c24b84808a770eec32f44738d8e08cc32f4029904211cc0ec89a10051135e16f809703c506de3b881b6890b2d9c348868f0b3512065b3825f138e21f433886890a761a2c087860d05f61a9c36c4247848e0eb2191c2df0166150404b869681671bf4059830084e310fc06b41cb90ce1a24191881f08fd02461388b6305be15840b4858d0b96078c180809109ae064c1d48865089a121424081ca90cb0854107880a87ab2d8c0b48199088a0f5223cc2af107904de217813704f609ac2b1847903051bfe59d86fe90c7108c3cd888c9087210c0f5483d8332111c41e48618b3e07aa42cc3a10461212e6f18b651a1614c46d4865d1bd6347c389837081ab13d406a448d85761232029c05316c91bfe4e286fe90931cbc5948a4d155e27743ae46f396ca36a4379439d87fa0a1c1ce47759e261294394460b9a16347c128860a86e31dd40ec83708de70764379479d9e261e7241ec199088a1c8a3f3c1310fcd20e641c8b668933187424c483b894a1e5241cc4970a7514f65b589990a791c264ee8aaf10d9184e526870883e7378c5bc823703e6184a29ec6590a79201e3eb8806906f2d9c415c6890d2110de3448867086d09fe13f81e28fcf1eac0c0882c8f1f1cd43ae42718a0e09c23a2c6890e891d8636e87e68e8b21f440b4719955e27343b040298a62378c05d8d930b620c9401482510bc50b1e5b786fd060201565b4850900aa0b1c13e43719bc6364c2d88deb16c6178c1b887188e63089c10f471991921e3c6f1871911921cc43a2427396d60cc42bf838704e607aa413cf1b0f56272a348c8670eb6129a33ec4e70296010433e869102ea1472411cb6f0182030c18084c69043378c50c880e903b10143d2481581760932179c31d05e520066f1854f02621eac39d88008ea3342c3a842f380820bca3a8cd1f10011c4e68587128e3712943a88b6a830f378c3a081870e361d463a888570c09204e75f8b690d8e23b43d387fb11921d44197480f8c621942404c7ff0c35175e2eb8f068fab3c4c75f8b690c461f5414c48078fb21412400c25112f11f1e7c187c68fff3aac4bc47fd89c21eca3f9c2b9056d1fbe3cf83470e82275c30d47c99f5e1f223f1c9f307911b9637288408bfb21e42fe46e593961e5206fca49148e1b9406f47d58e82221232ec65d0b611b9633286e48b233ebc2c847779f4e16622b6c56d122d1bfe43f86fe8cbb1ddc32e47d38e4a0d623e5cf1b022e272a029c2530eee014a3e4c6771f4e0dfc2c887248f233e043c8465f9d561b6a1dfc3bf0cbd1f1e1df8f968f67) (q (ReplayFast.packedGroup 6 0xb1c5b742f582621eac39d42c7869200c47c6858d13ba0b1c14883fd05ea104c1c8867316ce1a245b2887d0a12102c0d18315155e205c4d68719000e036436e86df0dc226bc47d89010cc21cbc04787b514890b1e79d8d0b04a2347c5148de31b2a178c4858b631e2600c47c685310176014c19284e1102a2da475f8b6503b22d9c40787451d5614ec47682c70b5a38846d482b310ca1e0c41e864303de12943ba884107f6088c7bd87b30cbe0d64392867d0f221e7c78d860f1bee2002163c0311f1a2d8c79d8561069206642178f7b00ca3afc5148eab1a3e342c1288d951216388415987471bc6178c29880bb00a60c945b18b6503b2203c47688150a763cec78984e1094a0f8c32383db105e37dc1ff83f7075e05443ba88410f66197c1bf87250cfa1e443cf8f1b1b522194400860e8447123421841ef9452378c68582511a3e178c48585310176014c192880f1d7e23b441e8f1309c23bf42eb8f1b025a1d3442083fb077e197c6fb835910021c9430d867d0f8e1f5438d862280cb28a47558d1f1a1609446ca890b1c420acc2988de3102a02ec02983250bc62d8c5b281d9101e14ec78984e11dfa204c24e882f10ca175c78d812d0e9a1f22018cb6f006201945b3875b10ce21f434481010d1607bc1f1833d097a0e241ed41ef96ce00c403281df96d604ce41b80d5945212ac24b80d50eb62a6428d843710fa219c344868b02022ca41a485d107fa0fb41f48b6503be15bc47384cd08ba162c1c6831f0f02089c4fe82230e5e04cc28641df86922a644ee822f03de27f4422831f071904ce45b88bd115e077a018cb6f1452378c68582511a3e36542f1890b0a6202ec029832516c601941828b6716ca076440784811d8219fc15987eb0b5a1e0c40a83bb076a2da42dd833d07c615cc27085e116c62d942448b6907fa169c2d6856107c6125c38680310a821bc42f9825f058e22f40d98a71026500c643e86710d1216840ae8b69145215cc5b18b2913ba0ddc18882930522179c0998511154e098401d805d03d61c2c0c4887101161b74525843d122e087c1c180310df21e5a2f0ceff10b20bcc2f041339652179c43e86710d1216840ae89dd0066292c529851f026519fe032830509022da4333c3e30b090e365b483fd071a0c422aec1bb0cfe102a240c065060a0f8c5148d0b04a2347c6f18d950bc62d8c29880bb00a60c9440a8849065e0acc3cc8651077603742408b6710fa1a242b886670e123aac02e80070d8215742d68e2110ca165c77f84e1005a17867bd8f3b062515761f18573096a07ec23dcb650a060664341869702e211ea240c4f5090204d42c28272860b2dbc18285ad16d616dc77e8d0b1b2a2d8c2988a291bc602ec68f825100a60c9427088150bc216ec09a8ec11e76388436386ef056603743f587a70c5221944e989cb0f2a21041fd865b0cbe0dfc392867d108e157209ac5e113ba2d945b38c23167621f434481350e1117863388b2913ba2da41dc8aaf138e13d45b38b3b166e21f4344881f10c6037c3c74305860a3b045b18b6b04e616ec2db8efd1a16094468f8a291bc636542f185310176014c19288151e760acc3cc8651077603743f587a70c523884432878313961e5442083fb0d7e15763cf88030c390c1668582511a3e28a46f18d950bc614c405d8053064a2d8c3cc865105663aac3608b6b04e616ec40a86390db616dc77e867b0c5213d42408aaf07fa0d244ee8f3b060a3884432845f0f2a21041fd86d90ade15745b3887d10d909ce5b483b909ea20e2032c06516dd00b61f184e7005a09ca2adc60f1e35019603285e10ab6224e44185ad106d1e0e6858a291a3e0944159886e8ab7342c2988a291bc602ec68f825100a60c942f080651c421b1c6ca82b3102a1bbc06e88830b4e16b45b1856107c63cec2b984a50b763c4c27088651d5619dc2cb855b0c8a1dd442083fb0cb6197c1ac87250cfa24a47bd8275091a0b441bb82f08bc33bf45b580650b763c4c68585311452378c05d8d1f04a2014c19288151e7617843c185ad1c421b1c37780851d820ed4449825d112f212c5148d0b0a62378c05d8d1f04a2014c19286c709c21e9c394884107f6196c32f837f0e4a19f4423879f1e36272c4374085953202123c1c8370bc33bf42f085ad1a1614c45148de30176347c1288053064a388436388150dde365415980dd16c63cec78984e11d5619ec24e8df710ca117c78d874d10820fec32d865f06fe1c9433e88470f3e0d1c38d87829127013c5b245e196ce3bf45b58f3b0bc1013e1fe89dd1e4e3ca43a08605076226cc20981bb08160464027829304c217d22f0cd0b0a6228a46f180bb1a3e094402983251c421b1c40a86ef1b2a0acc06e868916c63c4c5b28eab10ca19ec22f849d06a33c6c3a6884107f61afc1a885c78f3e3dec1b883b080cb01942d7ca9916d2021655789dd16ce023c46c81ca80cb16bc2d68d0b0a6228a46f188150176347c1288053064a2d945b181d91b2a242c2f1880f0a762da45578ebf13ba3cec2b0834916ce388443e8689049a3aac3f58747111a15cc1f1864707b637dc20783ff07ee182c0a8877510820fec36c827509ce1234032802d0b8e034404285e082a31ad40a8883c911b28a47558d0b1b2a242c68f825116ca09342988de3102a02ec029832516c607642f1880f0a76) (ReplayFast.packedGroup 6 0x3aac6d486db0b2a0f1c0ef867b093a03c459585870b1603bc6fb85970de6248c7058e0d071e089c1168281062a13dc0128869015a03d419340f19a1628a46f18d950b622dbc0148e2116ce3aac77e8b6316ca07646d48595078e077c02080cd16d63cec3448f131a1614c45148de3017636542d883250d8e08cc36d867b093a3e345b182df16de0d2427080f108be06440c9cdf7030d0646394884107f6196c32f83590e4a19f44948f7b08760dc40c18301032604e43e2418396de15bc21d88350f59041606080570802093c07d80f50fee02c432b83910f9e07ac133830707660eac0e340f19e263c6c079874d0c9903361a48401046a0a4428482ed034501065148b69155e00a45b28b6303422dbc0208323109a3e345b386891a1614c46f180bb1b2a16c41928e210d8e3afc75588ed08e607643b48da90b2a0f1c0ef86470e8e3cec4ee84e101e22cac29a86131bee0cbc37986b50eea21041fd865b01e6197c05283590a9e1c94491867d071e24a4137859f1ef603340c140f180822da45b78349145200a45b28b6303420c8c7c683e30a2a342c2988de3017636542d883251c421b1c75f8eab11da11cc0ec87691b5216541e381df0c8e1d1c55784011e762774270832100d61ad43ba884107f6196c32f83590e4a19f449480f51ef60e5c13a84e7080d010675f8b6f00522d9c5148b691d56378c5b18b6503b206843b48d951a1636a42ca85b1078e077c3a385a705be2abc29880bb1c420c94239834908023c4c2b08f3b13ba2dac77e8813093a0104047855911b2256412f8201020a2dbc0148b6703421da451489dd16d201042ac876f155e023c46c879b11b6207c163825f04022d8c4ac8b6b0bd23c4c6f18d0b0a6202ec7108d950b620c942398efd16ca07646d48595078e3aac409849d1d7e077c3a385a705be0d2420085611e762cac58c8b250942272c78d874d10820fec0798f8d05ba05a4218809108ae03c429f8443012a0c9c0a682e305c20ea42ec410581de16340b4809108ae03c42218095064e0b8c17083a9032903ce7898f1b0e9a210441f85c70d7d03c60b48457012a03cc07883a9096101067898a291bc6342c29880bb16de00a47108d950b620c942398efd16c62d940ec8b6903421da46d48595078e3aac409849d16d63afc0ef87471e7627742768105145213b47898de31a1614c405d8b6f005238846ca85b1064a11cc77e8b6316ca07645b38b6903421da46d48595078e3aac409849d16d63afc0ef8747155e0d242008f3b13ba2cac0208a2916563c4c6f18d0b0a6202ec5b780291c4236542d8832508e63bf45b18b6503b22da40d087691b5216541e38eab102612740ef8aaf0692100479d81911f1a213444480f501620e3c107c9230c61010619380411f1a1a2403589cb06a10416077858d020a064601480c116de2d8c5b282df080205a422b80f4820b0c9c02040ef9e263e343098605065e1602035c11711960814388806680832d945b7834916c600a4035819303f60d2c09c8285090e1134107821503d61a0c020819080d72dbc0148b6316ca0b7c0b483490802115c34b81e3012a041413281eb0d060b5c171804b00d603ba0efce210e2d068668585311452378c05d8d950b620c945b780291c421b1c75f8b6716d23aac4768b6316ca0b7c5578473069210047898f3b13ba1a242a2897d0d4e174c5b58efd1f1a0a3c04788db11b2207c16385e90342184c302832f0ff61fbc411883509ce09ac3478995149e17c20d0cb6f16562c64592827b106a3e345578f1313ba12840ef87fb148e1fbc29f80330c0a06844728218858f2d9c439885f0aa50a3e7c68b6f0692342c2988a291bc602ec1928e210d8e3afc5b48eab11da11cc78989dd051e28a45498a971a1614c46f180bb064a38843638ebf16d23aac47684731e262dbc5958b19164a09ec41a8f7b03be16cc6fb870f102623243f7849d0e8e0b1a147c6130c0a0cbc3fd87ef10462824147868e858f3c9c7948741105e26cc30141df9e2614cc250888680df1cd420a403189d201ba014cb6f00520b1c0188f8d16ce1d6c433887d0d121a2c08084b503bd09e62988de30176014c19286c71e7609e403e89d2805300a45b7435596d20ee427a81e884f31e9c394884107f6272c78d879f077e197c1aa85ad04f20d621aac3bf0cbe0dfc13ccdf70a261c92014cb63005209e40188f8d07fa0e241fe80311f1a0a4413c82c7047719c459489dd16ca134c0dd831116ce0174102831f10fa1a240ae809b0e1621c42d0898912ea1b7433089fd0e5e2914553843d04761e5c3b281fd166e0d521c4cb6b0ae60f8c28181bb16c908ee412823a84f30b1c003cb65138e2124338834916ce21f434485710a161d1443a89af01b223cc371800713fa1fdc3be8b6a80530b1c5b18f3b1452378c68582511a3e36542f1890b0a6202ec029832516ca07644078ebf16d20acc3f5802910920cbc13c80311f1a271c557867116522774270834916ce21f4344857110ea26bc106805d1d561b8c003875d0e8e1cd435a862904e62dac77f8573005a0f8c4e582311c423dec41d804103aa01ac432882f108215342a787b30a0a126432f82010f2211ec33e85ad0fa509ce5b4813504e50b1e5b78b6500623e341c485090b1a0b1c1a483fd010a114a1c4c2c70b5d0e0e34488ea858f))) (q (q (ReplayFast.packedGroup 6 0x21041fd8f13094a388442b846b1b5221942a7860f1e361e7c6fb86bf053201f67c682230a4101065b4808514522d9c5b58b691dfa00a410387450e5a3afc7558d0b0a62378c40a80bb04a2347c02983250c7218fc43e868916ca3cec23584e116c6365448585e31c4200c440787eb0f4e1d1c30a89cb04e63c4c78d874d10820fec0268769111a3e340208199081e10bc3b08f7b09b22202026c20716d21d143968efd1d7e28a47558de31a16094468f805308d6388448580310e8e272c29880bb064a178c40787a71e263c6c3a68b6b102a18e431f87eb0c2a3cec42083fb10ae13846d488651042153c1df861b1bee197c3ea87ed06b101060ab858d16c6051400f80230d060d242498199090e11c42228391009a038c0b682670ce61b2c40587dd041500c61e38716805300a45b7803100820f8c3f8833d0ed212142838b69080a0e92020cb6b00622dbc5b3807d01aa00c45b3886700821f640b5404196d628a40188a9913ba00a40208b6f00fa16b44be80f1045e18145b384ab0eb638845b280cd1f1a3c4c2dd8efd1e76342c2988de3017613247608da90cba0c9411986c70c7e064203ec031106d01062d7803196de00a45b180b107c615cc19e81a1081a2d940e380410b6e342c2988a291bc602ec6ca85b1064a00a45b780b11c421b1c0188ec116c62d940ec85610fe21da42d381a1080a06dc6d48595078e077c3f58233076a3e3402b840d018616ec2b983e31e7613844d5807f1d563dec3a386b50c5220bc32d865f06b21c9433e8929108220ec052854f020a01f42b98561063a104c1bb8095073a0c0203ec30d06220bc427b828706fa0d842ff8301043e094409f807d0142093c3fb81810855071e42c80570fee03aa018ca2900522dbc5b180b103422d940db8f8d03b2015c20685bb1a1614c46f180bb1b2a16c41928e210d8e08cc5b387f10ed201045948f3b13ba138455780e704a236a47558eff0062165436d8f7b078e077c36087a106261ce42cb807d049e142c07d87f708c60eb410282ff10c106de19e83e302d20d0a0d0cd0b0a6228a46f180bb1b2a16c4192802916de02c471086c716ce1fc43b4804116c63cec4ee84e116d23afc5b284731092039c0ec832f1b523aac77f80310b2a23b47bd83c703be1d1c18983231f19039e24b84f5036e013a058c029016216ec0208b6b0b6e3bf468585311452378c05d8d950b620c945b18b6f1e762d9c71080ad04661b1c76083b516ca07641858f8d01ce16b40c1c97d01e23dec6d48595078e1c5c3f5877b0c523aac41787470dca1b62073c02900822d9c05680b116ca2d8c0ec8ec11a1614c45148de3017636542d883251c421b1c77e8da90b2a0f1c0ef87eb0ef63aac5b78029008202c45b28b6303b22d9c056830b01ce169c5b585b71a1614c45148de3017636542d88e2104660ed477e87b91b5216541e381df1f1a122416f8ec10b763cec270874713961e5442083fb0cb61afc32f879f06b21874392854f0cfa24a47bd810516de10ec18084e70ade0d240c1844d0272116c42141058ac2161c1c68df706320c6c0f940e796d616dc68585311452378c05d8d950b622dbc710823316ce02b41da8efd0f723e3476085bb1e7625f40788f7b105e1b644208795139636a42ca83c703be21ba058c04100522da45b380ad96de2dac27a8497036e013c2d688bf155e2ca44ee8349133a1a9c1f9877f0792179426483ef1406281429e8462809f2abc59489dd151a2a1446d850500de12fa020ceab16c60104027802916de2d94066807f1ef6342c6ca85b10a6228a46f180bb1c4208cc19286c703b21fc43b48da90b2a0f1c0ef80dd1f1a015c2d384a50ae610342dd83491e26158479d84e10d821914417865b0cbe0d64392867d125221043ba86b50e8e165c760825100fa041412785370fee37dc1bb89db0b3e085a03fc02916ca015c5b787f10b4e103406080c3145215cc1f184010ac2277413a814b09ce0bcc0c1883508220b442b68b2b02fe11b41bb808b0e720984257855c809f01042dd8d0b0a6228a46f180bb1b2a16c41928b6f0052388436382331e263cec5b58efd16ca03347c680ad0b5a25f4078804f145200a40208b6f015a16b44be80f1069226741f08b6316ca10042e980cd1f1a015c77e8b6b1a1614c46f180bb1b2a16c41928e210d8e08cc78985611e762774557884d1d561b6c03f8b2b0b16184c6fb86050e1e1fbc33d88c91c160e3c11b82270502186203fcd0b0a6228a46f180bb1b2a16c419286c704661b6c5578f8d16c60b7c5b7834908023c4c2b0824904f6060c03f805713ba3c9c794874107621eec3fb803301ce1ae203fc7ef0cf600dc2e881d70162015c0338095060e0a1c20f826700fe03ec0e7404f9d820ed402781918fde1fec75588ec81e32dbc1a4843b104502c602b80f501d602c43fb81ea815b00a45b7804116ca03347c680571dfa2dac2dd8d0b0a6228a46f180bb1b2a16c4710823316ce10047898f3b015a3b044d583b5009e09746fb8eab1452378c6858d950b621c3c29880bb064a1b1c27088ed0ff61ca442083fb0d7e196c3cf865f1e360d644e587250e8e19f446489290d121cec1b88f7a815b00a45b7804116ca03345b181d900ae3bf45b58d0b0a6228a46f180bb1b2a16c41928e210d8e08cc2008f130ac23cec4ee8aaf109a) (ReplayFast.packedGroup 6 0x19dc3238da9094a3c4c2dd8f3b10ae006c77f8eab0ff6117c3ba8f1b108237dc3cf83fb0ea221ec3ce807c804f3b043c186b50eea21041fd80ad07fa142402a8027016502b67c686bf0f3e3c6c05280e2814302845b38b6b019a04ca050ca2916ca00a47108d0b0a62378c05d8d950b620c94363823316c62dac06685b7014201045b38efd0b763cec42b846b015a3b0418583b51f1a03c43b48da91d56165447680310ff61d1c3dc89cb0f2a21041fd86bf0f3e187440180d481e302845b28b67019a28a45b580ad06163e340148e211a1614c46f180bb1b2a16c419286c704660ed476085b700823bf42dd8f3b08d6060a066c0a100822d9402b8a2916d62d9c2028efd0b763cec014885713ba342c2988de301763c4c1a48e2107d2033454c875b0bd203e4760830b1f1a03c43b485a708aa221433c8aad04c20c94119831b0d8e18fc1048eab1bee0974476870f0ff6232409a40f181422d940208b6b16ce033407c830b1f1a3b045148a990bd2219c3ad8e211e263bf42dd8f3b0052081c4ee8d0b0a62378c05d86890b0a1d2425383f301e22cec09e8da90cba0c9411986c70c7e04ac0c841358e52160a095cf2909b205544ae895b0f7903e654c85e90956219c3ad89dd155e166c264849108aa2cec34688f908f2161401983f30279033602080a116ca2dac77e8f3b005203341858f8d01f236a45148de31a1636542d8846b1c4216540188f130a6202ec19286c70f4e08cc1da849d0b761da47608e211e263aac3a389cb1e361d3442083fb0d7e37dc15140f981422d94066830b1f1a388468585311452378c05d8d950b620c943638233076a3b04789804116d63bf42dd8f3b005211ac3a480f11ef636a42ca80310f4e12743f7882f0dd2272c4e98192819b00a400f802316ca2d8c341814516d62d9c1038aaf019a213407c8769155e2d8c4ee868910fa147c08289590ede202c40d86f5032e1f642fd8505024e065207cc02914522d8c0668f8d0142388468585311bc602ec6ca85b1064a1b1c1198eab0db63c4c5b58efd00823cec42b801f0e9203c47bd80f90cf612743f7882f1e4e3ca44d986030b2e0352082ca85100e1f3207ccd0b1b2a16c442b8de3119237dc38740cd96ca028416f8041080a0d241f4805700521c1c28482910486055c34b831502ca091c3c040a181422d945b3887d0d122dac00d8041019a0ff401482070522134c188805d063e06243b1812b13f903367c68305026502865b28b6710fa1a245148b6b00363b0468585311bc602ec1288d1f00a63bf402085bb1e7600a41038f131c4208cc31f80a10eb6219c21b868b09b21d2412e80cd07fa14240138198819b3e3444b40a1808216ec5b5801b1d82342c1288d1f00a614c45148de301762d9c71082330c7e0c943638f1316ca21f43448efd1e7600a442b846b040e13845b18d95121609343d3849d1b52219413c89d309b2272c36e8f1b0e9a21041fd80a11f1a03343b486bf068e186c071cdf70ffd033651484e10cb6197c42b846b1bc6342c1bf87250cfa37dc42387ff081102861a483fd05221634269839100ba274200dc0410052081c1fe834916ce2d9405085090522163400d813508c1006e014820701420a445b2850910fa1a2400d839b072219cc4d788b514960edc18f88ef01b20c52050c6890e321d1455789dd109a23ac4d7851f03da23ec480814113861fe40478a4914a61e5c0cb815b0bf9010675f8b6914522d9c7558de3008202843f88769110a00a42358e2113ba2abc22a8d951a1636a42ca80310e8e14c405d83250d8e23b42398b6516c60b7c0a2801f00461a0c2d185a71e76138428a832301823e3406680e70f421dfc77f8739149e05b411487e706263dec13a8a0e819b28a46f18b67008202843f88769110a00a42358e2113ba2da455784551b2a342c6d48595006214c405d832508e63afc75586c711da191c5b18b6506463e3428a80c105be051479d885709c203ec07c81530bfe033419e8aaf13ba13a441a868f08da17c2066cf7b105e196c32f83590e4a19f449488410eea20f406a40a196d2021475f8b6914522d9c7558d0b0a62378c05d8d950b620c940148e210d8e23b42398b6316d63bf40208f3b10ae11ac0568f1301423e3406687691b52165401887470f4e185444480d5924637dc37940cd80522da40508f8d16ce01040568eab1e7602c67898ebf1a1614c45148de3017636542d883251c421b1c47684731dfa2dac42b846b09c236a42ca80310e8e1e9c30a8785041d02865b38a2916d62da402080ad1e263afc7558d0b0a62378c05d8d950b620c945b280291c421b1c476847316c60b7c77e8f3b10ae11ac10384e10d4e10c43b48f7b1b52165401887470f4e1854417820f1dfa175c78d874d104221043a1404196d202145148b670d122d8c0148041040e2da43a2872d1d7e3aac68585311bc6205405d82511a3e014c19286390c7e11ac6ca890b0bc6203c71080310fd61d1c35a85c510fa3cec27084a501422d945b3868916c600a400f80230d060514020833d07c621f45b48aaf040e1da461183db0b1e21342c681990d661aa422285510129028603f886501ce1c242a78eff0446183c30e84991ef620ec4198791105e20c204ac267101501fe35a877514523aac68585311bc6205405d8053064a18e431f85c51e76)) (q (ReplayFast.packedGroup 6 0x11c4ee801b05760abc5b48aaf056a0c0415e8b65004e2d9c0478a9916c6010426b80250406125c1aa40479dfe17bc3b483128083277400d82af16d22abc15e8b65004e0ad415d8b67011e2a645b18a97004a1bfc3df8b6b0366125c073876900b6080c0b481e90efe0fbc524866114062814237866909b60dbc29e402796de009c5b5833d0ae6006c15a82bb06020abc5b482bd155e009415f8607117e2ca45b28bd713ba0e842818b67011e1d1454c84630cc22d8c27986fd0eba120c3418769099e0722013c01b055e2da415e8aaf004a0afc30389c7077219c445f884916522774214899108461cd43ae8a4b07062d9a012cb6f1452006c1578b6513ba2da455782bd004a2d9c0478a9916c60ad415d8301004e135c0b48f8d012e099c75f8eab1c42342c2988de3017636542d883250d8e23b423985611e7613846fb870f008e1da42d386f30c9e1d1c32380291ef620bc32d865f06b21c9433e8929108201043ba40479452378c68589dd00360abc5b48aaf057a00945b3808f153236542d88b6516c60ad415d8301004e025c1338df70e1e0d2426b81691f1a04fc276857b094a3afc7558e210a6202ec19286c711da11cc2b08f131e76174425e86550b163dec4168645105e1b6442087750d6a1d1c32786f280831ad41948150805320d4504821310f206fa013c01b055e3afc51482bd16d22abc0128b671d56388468585311bc602ec4ee808f153236542d883250d8e23b42398b6306923c4c5b282b51e762dac77e802710ae37dc38788c90e8e1e9c30a80290ed20e644ac80910de63e3449188888053006c157802513ba2da455782bd16ce023c54c802716ca3aac79d83d51f1a02c2013ca29004a2d9c5b58efd1bc6342c29880bb00360abc4ee8b69155e0af40478a991b2a16c4710832508e62d8c2b08b6503b23aac276834908023c4c75f82b51e76009c3b485a7073225646d4809103e216547c6825d078e00c440987470e5203bc43d8b2b0f3e01ac4e74027804a2d9c5b58efd1a16277400d82af16d22abc15e808f153236542d88b63069210045b282bb1e760ef42e983d5051d00965b78d0b0a6228a46f180bb04a2347c029832500360abc5b48aaf16ca3afc79d82bd13ba00945b38e21010a023c3a286890d8e11cc5b18d951d56076448585e311da1c5c3238747004e1da41e5839912b221942e4883d0eea21041fd8029040e1cb403f40298ae60d2400d82b505760c041578b651d7e2f5c79d84390052163437e8487073500a67c680f30c1e153c76a82cd0d55009e00d82af1d7e28a415e8b69155e2d9c7558de31a16347c12880851b2a178c710890b16ca2d8c0ec87170e8e009429880bb00a60c9423986c711da191c4ee808f152e1c6434487450f7e21f425282b505760c047898f3b09c21d3c25e8f8d165637dc30980d10c161cb44e186b50eb21dd449183c10a9e156c3cf4025803628a468585311bc602ec1288d1f00a60c9478982af16d22d9479d84e11dfa2d9c71080850d8e11cc5b18d951d56076448580310f4e1274013804d0ed2009477e801b055e3afc5148b6916ce3aac6f18d0b04a2347c0298e21010a36544858b6516c6076401887470e8a009c103872d139614c405d83250d8e1e9c7898f1b0e9a11cc24e8f3b10820fec026876910ae0d2415d84e1026e3dec3d9865f1bee0dfc1d78725124619f44108790804f3c4c5148de31a1614c405d801b055e094468f8053064a38842398efd0d8e2da40428d9512162d945b181d900621e9c24e8b671d561d1479d80270ed236a443281ee804f3c4c5148de31a1614c405d801b055e094468f8053064a38842398efd0d8e2da40428d9512162d945b181d900621e9c24e8eab1e761384012801b055e2da40428b6306920aec79d81371ef60192012cf8d1115006e5b780410142388468585311452378c05d801b0fe21da444283250d8e00a4235833d103a09542838d951b52165401880271d821fac11980dd16c62d940db8f8d00ae215c2708df713b6248c4e9802502a603ea012c33d103a030406185bb1e7617fc2088269050e3dec4478313004a3bfa013c0410142388468585311452378c05d8b6700361fc43b4888504660c94363802908d60cf440e82550a0e36546d48595006203745b18b65036e3e3400f80230d06009c0a285a7080a0fa41f185bb1e76215c4ee84e101ce1e2c3bf8eff0e723aac52786c102da37dc11389db05e2248c13a85971ef60c4a013c0410142006c3f88769067a207412a850716c600a45b28057067a207406080c30fe2101407a80fb02a617fc20f85350be5006e0148b6716ca006c02080a11c42342c2988a291bc602ec68f825100a60c943638233067a0f8c2dd8f3b0e1a12941fe858511260fa43b485a716c636546d4884b10ca037433b80271d821e0c35a862900fa15cc02a8047016501f67c68ec10b7628a442b846b1bc6342c7558803014a20ec43d879f1bee187a013c87d0d12277455785710e12041428489590551006e02080a11c42342c2988a291bc602ec68f825100a60c94363823307c616ec79d802910ae11ac789870d094a1614449876916c63654389803101ba2d946d488650cee191c01380a10082388468585311452378c05d8d1f04a2014c11983250d8e00a423583e30b0a1da4389803101ba224c5b18d9510ca) (ReplayFast.packedGroup 6 0x151c04f40ab82de006c1f882670f0e0ba204eca2916d60cc400d80170baa192c0fd8b6b066a15cc00d855508d202741b9810301561672081cb6b08d2006c1b9870508f9040604784cf0b9103e65b5808d0ae60cf41f380e281df1d6c06ac23d16c5034e2c48077033d01e601280bd00f102760128b6b07ce023406a4039813a00945b385ab01a60ae41f580f900720d242ce83d3081e02fc12a84fd04f603cc595810301ae04ac3ee8301000221f408484ef0b0e0fdc1c2856301de12ac3298607008103be5b1823d02e6010c26f86ce807316ac01280390e7e06b4097812a813b2d9c34a860d03fe00942d582b907d603e427e80f301ae04ac0fc812f013a267443e86d50ee200943568100803b008c00e40178022005c077406580ca197a094c7e9025105060e58b66825704ac012413d80b6009209cc3530d1d04de3808025804a006a09aca1d034e0b92099c233076901ae32d806a825f07e4216412d9b5228a46f182fc825704ac381827716de16ac07c823d0086137c06982b907d60d242e8862d07b602fc1ff83f709fa19045b289dd02e6075c0ce81951532233a095cb6916de16ac15c83eb16ce2d8c1a4815f0986277407c862d07b602fc20784fd01e619041318297070504a60f182a1089d046604f8752821319940bd880c81c7038c1b340e1801e004416580e0820b224445281e881f300940068013017a10ca079cb6f16d6151c0cf40f18dc60392012c5ab004902b654c80ac81df2dac1a282a681d32dac2b9808d0c120d9c06388290379039e5b58579044203a41b340e3818e182206acb6b0ae60cd41b340d1946228d404740cd8d361a9438540c3881e0ef2060cb2908820842059c32508e502c675585bb08ce18fa057cb6b04da1c52056cb63047a13b41bc8464814b02e40844067851a019a050cb6316f2075c2718194812f19cc395405b96d60f9c3044025803613bc5b28b67015a016c012801b05722da405784050252035c1ef87c116c6112422582df0602172c0f1842d07ba04e4341856a804b00940568b67092e2ca44ee805b117e2abc27a83c90efe1bfc44d879b07de17d432c809716c602941aa409790ce2a642fb85e908de1af202dce211a1614c45148de30176094468f8053064a1b1c0588ec1015a2d9c00d8b6902523654485824d0fd6035c21a8f7b16c6076439b8233076a00942db8f8d09c23cec6d4886513a6028430a882f0cb637dc02d88d50035016e77e805b008e210449480970e7a1e7c30e87ff09121cea058c0ad16ce00944e386891652125c3b085710e8a1834375861308c623c44fe40ad815a2dac23a801a815b2d9c5b580ad0036009443e870911aa2da2056c01b04aa1fca052c405003616ac06b82df0ba613f2050c9d30b761ad204bc4a90b32019202ac77500a902463dc879500ff20bc420807d8cb624a4035c65f0cfa0196392837f0ed20d6202ac7471e26015202dc9d30b76272a02ac05502323c4c77e8b6b0e5218cc41389d880ab3bf433d87471dfa2dac39486330f961362026c8190061011e3ca87730e9900960128b6e805304c409782f50a31009e77e85d71e3604b2012cd0b0a62006c79d85ab004a16ec46a8b6b1dfa38842778f8d16ce2d941ef871d0252035c1588de316c636541a08f7b017613840ec85b11a3e0c9412882b30d8e011a012c01b0052112415c85ab08961c8c4fa8b6709de0d24344802510ce2da40138aaf14fe1d1443e884d039622ec01985f50836293435b858f0c4900a65b3801b0b561a2401288670052250423f402996ce006c2d58689004a219c014819f0fba11fa014cb67003613bc0128b6916d610dc43e84ab0692006c2d5868910ce0ae45578553109a072c13180410fb2116445385930b1e1bb432c89430c55009600d82b916c62d942d5802716ce27741a486890e6e2da455784fb14ce009421a8341109a21f401483e30ae60f6c207858f01a21d84103872f1656012421c88590d660a4c3b3818d1021009e00d8b670b56009c5b288d516d6035c1a0871d0252388468585311bc602ec6ca85b1064a1b1c1288d1f05662d8c0ec84351ef609c47c68efd0b76138479d80479b52219433b87fb1bee3aac7898d0b0a6202ec2d88233064a1b1c06e849d105e196c22f8f1b0e9a210449484a906fe1c943bb8fa30e7a1e7c1a3871b0ea2186a013cb67004e20aa020caaf109a1842013cb6916ce2d941a4801b0b561a2415c8b630e6e13ec4ee8aaf004e112422584350e46159c43e802907c615cc1ed840f0b1e03443b082071656012442c84390d660a4c3b387cd0d9629ac0c640299bee3bf4685853116ce2d9438e8de3102a02ec6ca85b1064a2d8c0ec801b004e112415c85ab08961c8c48583c7101e14ec1288d1f086a3dec27d8f8d09c23cec7898e2100621e9c24e882f0cb636a443285d71e361d34420892909520dfc39287771f461cf43cf83470e362022013cb69004b006c5b184fb02e60ae426f8aaf0b5611dc27f84f1109a27742b083490d1221f413d8b2b0b0e184c4dc858f03a60f6c0ca83e305c617e200dcb6f00360abc75f8a29057a2da45578b65004e0ad415d830116ce3aac4ee808f15322d8c7108d0b0a62378c05d8d950b620c9436388ed08e6076401288491e761384020809709ae099c0b4813f1f1a00a41678da91ef6165401887470d6a)))) (q (q (q (ReplayFast.packedGroup 6 0xb5443e83250d8e1b6c12e80890fba1f643eb87331ef620bc03589290a0a014442040899e261d0400d84671c4216e405d8da905aa0c9436386db04ba007c00c87790dee1c846ca8f7b103220bc1e381df00d619ec044892880a33b0402880e2805708f4043813f0d0a0894294802a8113038c420402f855e03dc5b2801b1452128c04981d9055e0ff42b0834907d608f4021801f011203044ee8aaf0f5e2a14093895905d6176c17c8319013a00ba044cefd10fa0abc1fe834900360fac0528d1f0e823b0479d869f04aa0224176850904fa19c402e80d90e1625fc4ba86af019a13e2044c01b1d56119c2dd863f1c4228a46f185b901763e344ee84e11b5225ac16a8d950e3e0c9440c8f7b0d8e0f1c04440f780361da411540c190fa0d2400d8043047a0fac05280c1016209543844093803e00642ea8573060609a404980da81d3086c5e1822481b710b403c81e28163005c27a80b1003608f404383eb008621f43388b6516de1cac0b48255017a13942b887870c1a207c262867110fa005c00d84970d5a097c43a849b127d0306157801b07d60ff41ec4099803628a411e808700861c84292814b054a1ea43ee80e510fa131443380988137006c5b28b6909462dbc51480b1047a021c00b85230d0a21f4338809b023e01a43ee830101ee0004448870b0276218a04dc67116de006c5b28b69094610b415e823d002e0fac02180e504aa1c1424b800104be030404d813b127e1b5c356868a8137026c3a5813b02920b6a058c01b008608f41f580a48113077c048404596ca2dbc022801b13ba0af411582bd003621f42518a29060200043ee879305a209dc05482550ed61dc42ba881f11c20ce420b876f14d204d2022cb6516de28a400d879313ba0af40968de313e20c9471086c70ac212241fe834909c23dec6ca8ec1016216ec021823d03b23aac6d480e9003e1d0404382c301b609dc07f85a71e7606b468f8819078e1c5c07c83fd00360fac76080b10b76010c7558a2903a60114175831103160a440448f8d020103e637d8267050e09a41888efd044e0114048860104ae3e340d7863481b7006c5b7834901d20b0c5148087057a15841f5823d05e212dc06d818b044a089c2d3822a81b7006c1f58b6514520af425b82f116de03a404384a3047a03e4514856107fa05d4133818514020a1c1418225100a0c24113852b035e036a07cc80b027e078c14180f9045501162d3856106921e0407c804482033bf404840ff857a08ac00d40f98ac2169c295873081d32d945b789dd057a12243418a290ac2006c1f58043047a08ac05485a7017a03a417885cf044e066c26a82670a560a0a074c4890d060ff413b86fb04ce0a1c205814506220b6423240e39e260ec439440d38cf61ee2067c5230aad02be0b48f8c81231d1c4e587a7012102a61158be7112902262b9823880ff1c140d280f10da101f604683f101c901de5b1814511a100d63b484cb019d005e00b8b6e80532abc248401796d600d45b18b67002e00a43d78b6900360abc228402980361da425983e7067a1a845b48aaf02c5005e514802916d2006c05f80bd16d60cf42b9808d16ce00d45b187af0ed201f446c88db103e005c2a380f30c96131403b824480fb2d9c4ee803516c62a643c6402996d60cf41fe80290ed22172014cb6b015212947898eff1c4228a46f1812d006a364c00d80b91a3e094c11983250d8e36a440c80f90ae60cf41f38089037a00c406e825d1e76034c03f84e11f1a2d9c5b187af1d821e9c01487750e0a210405783fb1ef601f2054ce21025a28a46f180351b26006c05c8d1f04a62dac0468573067a0f9c1b3813d01a601fc2708f8d16ce2d8c054801b16d60cf4046857307ce0d9c0698769070214b2054c7af1d8204cc014870501520e042264029825a28a46f180351b26006c05c8d1f04a60c943638da910322dac19e83e71e76095400d8b6b011a378c01a8b630eb63bfc28e80e909a200c47bd8eab0fd61e9c01440d3806a2d8c5b3875b00362dac3ee81f9067a1dac38282c10ed21d5203fcb6716d615cc01a8b630eb601fc3ee876b026e1d5a03fcb6b066a2dac2b984f316ce09543b4803516c61a42014c03516c63bfc5b5874700fe0c4c6fb8028813b161c31e407f9dfe2dac22f85971076171403f406183561804050403596de04a400d8a29047a02745b28035028a0744081880b00c2128c00d4061890a2da201acb6b066a28a4030801b0a8e07ec5b28b6b0baa005c2b98129047a02341f8804306ce038c382878701ca00d41e2406196ce28a45b58573003608e400b80ff01a604bc5148b6b0ae603fc2aa89f5003608f4030808d07e2038c0f5809d16ca175400b8b69155e1c140e0810081ff006c5b58a29011a08f400b85d500860fc42b9812f01c601840f5809d16ca1a0c07387c3025205440f58b650d0628a400d8573047208f43e180430ebe048c05180ff09d6065449a82bd13ba25aa07fc0ff16ca006c02180a1031e0abc49a415182a22da400d804309d606543d741518e0a169c0728123014620dc05040ff96ca143c07f83c2825f0cd45b5409d8ed20272094cb650252006c5148171047a040c5b7412996d6006c1f883a102de05c420c8b67047a02340218b6f002e151c09481e3052a1c142b48b69025719cc084c87d0e55040e5b5808d0ae6) (ReplayFast.packedGroup 6 0x347c2dc80bb1b2a094c19286c716c600e477e85bb002e3b0409980351d561e9c3f587470042272c0238f8d026e16340678044809f013c76081331d5623b43fd8021066e00d412f87470002272c38280af008d013e5b38031009e1dc419b404f80622d9c293878c808f00bc7bd80311e7620bc00b8047108224a4270806a809b00e4024c2550a0d00be01c802f004a1da412a8b650a0e1e4a017cb67004a00c439080bd017e009c15784e5005e131a01cc025004e0abc0544027809a00940138f7b0e3d009e0268b6316ca07646d480311e7601245148de31c4236543d180bb0166013c7898b6900523bf403a86c700721e9c24e882f1bee3afc00b84e11d561d1c02a88410f66019433e89290f223e34013816900ce347c40c89db030e248c3cf82f5139d019e01283eb0172019a01cc04d16c6009402183eb1b2a01245148de316d22d9c7108b65006a347c05c8327016a00e43c3817d155e049a027cb670d122da45b3887d0062013c611801709ea0094038802507d6013c3b48a2c80e315c425d860d103e1ab42e0404f8062005c5b384970062005c5b484f516ce097c02740678d760c9a02ec1690081013601885ae809300c44f88b69004a12141f58769145a02da01cc025017218ea01acb651b520764026403196ca00942d580390cea2da2014c025011a15cc5b3806700320cf41f38aaf145200a405c8031057a0ad415d830113ba023c54c837909da2d8c12d826f06da032c1734031867a0094083802996ce019c5b2802900ba0ad415d874f079e0c0415e8aaf004a02341f3887d0dfa27742238035011e036c0778379012d00a60338b6516ce2abc012808d0ae600641f3803118021834303887d003a00a4344868313ba01c447b804880e3277434480430e3221f45b28aaf024e023c54c80ad152e06540a680df015600cc10088bb097d00a65b3806716c61d6c0148b6300f100c6038807b00ce2d9c7558e211452378c0968da91a3e0b5419286c700e2365440c8b6516c6076401886c1004a1e4c2708f7b011a3e3423386db155e15cc79d83e700ee213400e8647071e20bc035892910821dd46fb89db1246165c393407b80ce2abc0128b6716ca27740478b63024e023434480430ae6006419e83e710fa0074341819502ea02ac1fa81fb017a1da4061828a80e301c403cc8d9028101de43e88db11b2271c3f1810480e32d9c033875b0051019e01c8b6480bb0cf4012805d0b5610fc07080f301ae019a02eca29004a0cf41f5805d0ae60cf401283eb00e21da43d7407189e60f4c0fc80bf026e108202ecb630baa08f40218071002202fc16f86c3034a01f402e840f0dc61a2436a4071804a023419e83eb047a010c0388015017a079c0d2807d0ce603b4084407183c61a5c30b406780722da2020c787008101462b9854a8037006c02184ed015a264c17540418d2e09fa015c01b0eb603bc5b1895900ed00863dc88c30c9100665b7807100322d8c028802b09560d2400d83eb13ba2a643ad8205002e1da4516858516d221f401080410052132430382bd0cd624fc366405180a2019a038c019106e2d8a028c01b069206642238137088a192c0fd807a805700645b1801b16de28a402882af05760ad45b4830106920b0c32a87870056050a028c05116de006c1f5806706920f4a033c01916c61da441b405190fa006c00c8b630eb6095405f80bd09ca00bc26388670d1500be00d80bd16de02fc41a84e510fa1f74180849b027216741c2827a80571da45b7875b103614743b686930d2a1f5c317402180362dbc34984c9055500665b7806700a20f34514801b0d1200843ee801916d20d2443e87d90fae00bc01587050002097c17d86b10d150146028806780360d245148087008608f41f5868900421f7416180e500e203a409f878707a6006c1a48a29010e010c11e83eb014a1a2401087dd0586039403880e9027e1e1c0348565023a01cc08d801916d215843b485a70a521a1c43e81f70e56006c02188370ece2d9405080a704cd008600d8043145208f41f580a500322da42b08349010e008400f807900ce1da4028cf3b00a22d92033c01b145202fc0498efd008608f41f580a500323afc5b48e210692378c68f85b901763aac3a0801f16ca36a40ec82d510fa1dac19280b30dee1dbc39086c71b2a3dec40c83c703be204c069802f00aa0e2c03f858d026e05a40cc8705079a019a03fcf7b1f1a138403589291e76210203cc0e501e201c4031807301d201e409f878707a61da42d3817916ca21f43bc869d0e561dc4030866b0a4e022400d8043047a0fac052887d069201e43c3801916d2021c2c680b1072a0a3406d891300fd022625d8587072e2abc1b2840f02c20122028ca2913ba006c05f80931dfa014400d83eb0ade0262028c043047a0fac052801916d2388468f8de31d56076402880891e260f2401740899d7e16e405d8da905aa0c9436388ed01663e345b48741040a007c00b87ef10261fec1e38117103201046ca4051826e05a4210402f8036010c11e83eb014a081400b89c709ea19c4058877f029e198200cc019005e0abc07b80c1013620dc0224019803628a41a483eb0d3e02fc0498efd04aa0ff415783db1e7600bc07b85bb1c42378c021823d014a347c2dc80bb010e3aac2338741003e006478982ed1f1a13845b28da903b2)) (q (ReplayFast.packedGroup 6 0x2dc1e8407d80fa15245b3808911062dac2604089821a044c044814c80fb2d9c59e814702b62d9c12f8b6b16ce2cf43ee807c82b71524441414796ce1f740a341578fc2269a062cb29018904662be823f07ca046209dc85f027607f20aac9e50ab1054e580857300c901f657e807c8107020c2ef4151947a311451d40ab869a0cd4055414f967a097c087414d91062daa0a4c7db15d5050e58080d106c505060a687d11886288209ecb2b0e720962054c33106920d345b58b3d0151026604c880a81ff2cf407f4135862e04d209dc7970b7d02b628880ac821f1414087413996d610e41964077927201da022c275008904de5b184df03a2065209ac26f05dd04ce010809c820724c4081412f960214bc575407b869a0cc403d8b6a821f27bc5578a848063008401840df855a037a079c35d01e502be3ed80ae803b043c00e40fd81fa2d9a096cb0115fe03443d840df84d2037c36240c195ee0302079c27706b603cc50e4129858a0dea092cb6b011a0d8c091c9e5020d047e2d4840307b5032e0658852823b2dac13a868082372d9c59e825f0fb61daa06cc0d916cd04662d2824a822f2dac2b9833d06c5041e580857315d5033614d8b670fb61f32045c08b061e087a05cc34d01720fac06640618fb60182082c7db15c502d619e80b4819b1004066410395fa0154572401d803a2282080c73511a503fe4f2809c81fb17ac60885cc81f306e40da808e809b277c02640658fb62c7c03240f79e620fe2012c115021a0092033c86700cd00de01b8b6a810307ec040821c81e7053410e40f1853a0fe2077c7870dcd03b60a68a2281d321dc3fa40e3967a025a06fc2f705e1036e2a4852f043900f601e819a8153279405440d98fb602ca023c577008e122a06bc4eb16f10096012829e80cf1f6c03340d38fb62d9a03ec93100f9009e013848a81a32bf40468b6a819f27bc02640ab95d2310c05a4065967a27bc575404180ca02ac02040cd87b22f6c1eb40c58ce22642061c39117be0e4a060caf10ec902de1f88b6a816b0d3457140b396ce2cf43e640798b560cf403c40b196022bf41b34067967a21f43448066815f2cf412f887d0d12216a056c01b038502ae0ee81e5087102a657e8ae518562bb204dcb010135029658080a48017271400540a796c605dc3db40a595fa026a04ec7db16422bba04dcb6b07e202341b3409990ce04fc5b140978fb6024e58f8aee812307ac01fc32b07e200fc1754061963e2b8a01bc33304d2018401b40398b7a00e2027c5bd009d0226498893303d101ee58f8afd00f5021e5b387db16ce00bc43e8c1d109d01fe59e8b6680fb2c7c4f78aee80f7277c573400b96362ad4005407987ce0f4a03bc66d0b8501d639c8a3880e32aa45498a8e80d707ec0fc82c880cf1d6c42d406583b6078421c4061973e0da202fc1d103aa10e202ec241005d01564f589ed03d101467bf8f8e8073188401c404f8c42013a01ccfe50071013e7f18038808f3f8402340279fbe011a005c00b004d013658f87db006900e601c8fec808f00e47f5404596d60cc41f1836a80830e8c1cf8b7880733fa45808fe6806f2dac199826906d500d65718c3b15d500c658e89ef15c500be5b3887d0fb62152015c6a30d3212e4014c6990d461b4a010c9390041009e59c8b50804b1f843ef81e8804324dc0f4401d93ee27e40f4401b955e2d9402b8b688013109c0044019883a0022002c05f0009005e5b7801b00520cf4514802716ce00c400c802516ca22541fe80170eb600ac5b1840b0baa0a1c3824017803600a40188b67004e0abc07b8a29004a0cf444a89dd003202342b983eb003a09545b286f1004200c45b38027055e03dc514802500360cf444a86f11106005c12a808d0ae60fac00e835f0f1221f408c881b0d1500861b682690e0a17545b18a99084a00ec28e805103d5006e018802113ba00e400d87dd004a02fc1808b6509ca2d9c013887d04aa0abc1f5801907fa161407b82870a821de42ee826500562d8c01b81a30d3a144401740218072006c3ee8025017e0c045b281f909ca2d9c018802710fa02f412a82af07d60064284804105120ff42c281a300561de200dc031004e0abc07b803909ca2d9c0188027004a06b443e82551452378c68f80191c4201345b18d95008615841298b65008a044c08681150fb219ac07e869d005600d400d8a7114f200bc09b84ad02d20154382875f00c2013c1448403135a102a00dc03116ce01345b28027004a00641f582af16c6006c01089dd0f19008601880171c4228a46f18b67004e00940d68d1f0b7202ec0268d9504a60c94363823316c600e412a80450fb200d406e8ec10fd63bf42dd87a7004221f45b2869d00320fac157801b047a010c75580c50e8e049c4e580471f1a03445198258805f38845148de316ce00c40138025035a347c2dc80bb1b2a094c19286c7046603745b1823d10fa00bc7bd803904aa3bf42dd8f3b002e3e342708eab0d8219ec010882f00d624a442081b101221ca4760886d1e25015601280bd017e0172027c043024a1d7a022c03116ce0064013802507d60abc5148b6316ca006c7108de3035a347c2dc80bb1b2a094c19286c700723bf42dd8017009e2d945b18027055e00941f58b670062006402288db11b230dc00d849e808b38845148de316ce00c40138025035a) (ReplayFast.packedGroup 6 0x2abc0158939126e097c0a7815500de0072015ca2916ce2cf45b489dd163e001c010802516d61f6c05a8b6302a60f8c4ce854901162d9434483a10d0622fc5b28b67167a2dac1f1802f138e031404c83a7006e17fa00dc10500ca00c40b080cd00361f6c59e89dd02aa043c508810080372da402b840502a221644c1803b0036280c2124025925a2bf407f8b6680432d8c003840100162dac2a2851507c60cc403f83a116ce054c118802516c62dac2008539004100960a68b6503aa012c5b380fb01d601dc01087f712b21dc45b485c9039a2abc07c813d093d00865b281d500962c7c4ee80fb01ea03ac03b80c30fee2564149809716d207345578074801703dc0284007805a00940238b630016001c0108f8d07fa0e241fe80211f1a0a4400380250475001e012800680170094005402790b225642e4400b80162da2012c02d004a00847c6802705220ff45b2850916ce019406780a916022dac1f183a1070e068a013cf3b004a342c1288d1f1452378c6ca85e312162d8c29880bb00a60c9440a8b691d7e2d940ec880f0a762d9c710868900ca033c59e80a90e8a0acc4328b0116d63bfc02287eb0c8e1e9c0438f7b0eea20bc4208026804b19bc79d8b1f06922d8c4ee80250692342c6ca8b631e2600847c685311452378c05d8d1f04a2014c19288150b5a14bc2a48b671c42013436386ef05662d944328b6b1dfe011404580dd0cee12941f18f7b1196191c3fd8729074220bc420802705220ff428481a2804b009456b80ad15c22b745b5810707c6220c1d083db10b2140c5b48b650d06103c1b88b6710fa02cc106805d0b9203b2012c0390cd6055c3f0802516d6220c5b48b6702d621f401540398072220c5b580ee80730d245b18b6916ca2abc0718b0115b22bf45b582b707c621645b3887d0166046c36488d9024d009e5b584a51dfe3c4c75f85d71e363aac3cf854f0071008601680270042011e5b3867110fa1a240ae814d00ca2cf43ed85a1127224dc5788031025a02ba010c09d16d2009c027833d145215cc5b1867113ba2d9c59e887d0d12057402687db0b422d9433385490ef200bc04587710ede21ac5298021008e2a9c1fe855c813b009c005c00b16cd013e5b5805116d602745b34027804e00b60338b66804f01fc01681330262013c1288d1f1452342c1598d9516c63bfc7898d0b0a6228a46f180bb1a3e09440298325102a178c3cc8651077603742dd84a51e76009c7108864805b01fc0278131027604cc5b1802d1ef628a4755833107c63bfc78984a51a1614c46f188150176347c1288053064a36542f1890b16c62d940ec880f0a76097475f87a70e8e1dd41c580c101e2272c5b387ab02a6216209dcd0b04a2347c51482b28267013c0284131809e04be5b58051819e2d9a027c051025e224c6858b63025e0cd45148573094a01442dd8f130a62378c05d8d1f04a2014c19288151e76220c71083e30b5a1b1c37782b301ba04c477f885904ba0bcc7bd882f009e2d8c097805107c60cd42b9813110b20bcc18e80030e1a095444185ad16ce1d145b282f1126a19840ea827709da050402e404f9d821e0c3d3804e826304bc02888830b5a2d9c026412f96d603de05680ef95fa038e0718b6680a316bc03f8a291bc62d945b181d91a16365448585310176347c1288053064a178c4078ebf16d23aac47688150a763c4c79d8b671c421a243a2824d10ca1d1c41e8643009a3afc476883d06923c4c5b58eff0ae60f8c3ba85d7010e21644208f1b0a9e0dc41fd8f7b00a103a64418b6902b22d9a043c1310f561cb41038230809f1dd44e588411e3624a43cf804e80731e7401c404f9ef6138404340398f8e3dec27087fd0cfa189c01c402789c219dc3fd849d0e5221041fd865b009e0d64013867d108e1e7c78d89cb1d56165a060cf7b09c224a43d9804f0cfa04ea043c73d1f46021a028c4a50f3e1cf478987a70c361dd431180f700a224a4043c6630b22021a023c9e5026603a45bd403980723e8c0238358810f011c01c8358808f3ebc023404f9f5e013a01ccfaf007101de0438b6680e3003c077402980fe04ba005c6890ae21834005887d167a1f6c33889c713ca021c017876f0052030403b850500e104ce5788b1515dd027605689e515fa2cf404e404596c6052c5b5857f008a017c02e403382662b8a00dc01b006504ce6218ae881e33c4c25280f0818321f43448133018212ea0b0c7e512722b8a06cc4190f49021e43e80d880bb2d9c043805d0fb621f434e880a80631dc4018413b804e0d62028c0511f49013e7ed804e804f3f6c013412d93ba04ea08ccb0115fa04b2018cc23006103be00680ee808b01145b540e981d22d9a089c4dd0231040e0888102803b044c00e400b90fe002a059c1750165055659e815482bf2cf42f640318ede00c20a8c0971145006e0a887390035056e344895e812f123c24a83ac809b277c04b804c82871c1431640e98d12217c07440cf967a033a04bcafd015a025a04cc8670131045657e814281c727bc071407b869201ea081c115020500763ef801c82af24cc0ab4159967a27942cd414d967a27bc030414796d60cf405b4099903605bc04c40ad96ce24c4499825f0d122b8456e88508037006c2888b65038a2eec056412d81a204b404481e2823b1ce40ac878a816f2dac1f8811c8113))) (q (q (ReplayFast.packedGroup 5 0x8f404680211602086c036887d0f9a07ac3ad802716c900e6157800716d602341f8826906760da43c48438806f256403b403196d609bc065859e80572d8c11e813f014d009e11e81d50079008e0688022804b2cf4012401b86920d340a68b6680132d9c3ed8a2916ca006c003803115fa2dac19e809b07d603445b3803716d205645b180430056009c58086850e0a0394039811704de1a0c004814501020252004c01b000e0fac0188afd01a2045c5b5826f067a026c5b3803716d205645b180430056009c58086850e0a0394039868300122cf401c82d3032a21f44ac87cc8073006c00383eb16ce05645b180430056009c342870501ca045c5b5826f03d604842b0833d0c6e15242d380db01ce02843438185007d00de00d800700622bf41f580d1004e2c0400d8007055e2dac19e83eb16ce01dc3ad8b630d0a0ff40d2403196ce00c459e89e5012500c6015801b000e0fac5b38357015a2b5c56f8b6b028e009c02d8573011a09bc1b3803116c6010c2ea870501ca01cc01b82af05761e1c5b485470ad2096c09540378036001c0568b6b011a0d5c1f5857306ce00ac56b8adf028e016c0188b630086009c2ea870501ca01cc004826f07a6152410f80e701e6027c051868709da0242018cb6700362a640ac80f300fa2da2015c01b000e03545b3875b10362d9c59e87db01f9006e5b3802b00362daa015c00b0b560cf4070802b017a13f4046857301ee0f9c1b382b90a8e16741b9855e805716ac19e80e1011a15cc07b83e706ce01e41eb806b06e60dd42af84fd017a079a013c34f0b6900964f28060804702c40638114803b2dac00e80ab06cd008658f8148803b277c083400b96ce019c5b38b3d16ce21f43448b650fb601ec58f89df009a001c5b184df0e6e2dac1f181070dea145c42c4007800e0abc5b28b690016008c5b3808500ee0074010895916c500861988007055e2da45578b6517ae0af44ee80cf02a60082011c12f0017002c2b98349000e0abc5b48aaf16ca2f5c15e89dd16ce021403b801b003a023c0138b628043023c2e4885880172dac0054007800e007e5b38b65003b1a24011801f00ce2d8c0a28683167a017200dcb3d0099001e00d80070042006c00e805080432dac28a807f0091007607b8b6716d61d6c43387db02b603a200dcb1f000e27745b18021004a2dac1f18b67167a1f6c0a98b65016a006c0038021004a2dac1f18b67167a28a44ee8b1f0fb602d44ce8b6502a62d8c2b085a70a92150c045801d00ae1034202837700560f8c4ee82f104d2172c08e817e805706ec18683110a220a4c458873902fe037c0d4401d96ce008458f89dd16d2) (ReplayFast.packedGroup 4 0x3e0048102801b002401a400796c605cc0058b6b011a010c09b87370271001601581428007000c59e89e515fa0082001c00316c600b2001cb6b0662002400389e5047a2dac04683f100862c7c00287dd000603945b38b3d004213145b28107014a0224382805f0131000e00287dd00122c7c00380b713ca007c5b583f116ce2cf401081250046029413b810b00e6007c0f5800316ce004c5b48159006e001c5b287450b92009c3308140800b2c7c5148007003e00dc11e8b6b011a0fc403f8015001a003c00880190f0e1c140388031000a07ac03480d302450056003823d16d602341f88043002a006c00a80071452002403f89e500262da411e8b6b011a0fc402180bd0ad219cc0318b6700422c04011825b0211006e05e80e48033001c11e8043017e039200ac007001201fc4f2811900422d9a009c009000e08f45b5808d07e2010c4f2802500fe004c5b3801501ca02fc010801b023100565b5870d0192001a009c007004a007c00a8013145208f45b5808d07e2010c157833f017a04d404180e7034a039403180190806104c0f581f50242138c06b402596d60094006801300b20ff406c4025803e001c012813f0072078c2518b64804b00245b3803b069a009201dc009003e1f745b38b3d16d6001c1f88043055e04d44f280371452)) (q (ReplayFast.packedGroup 3 0x2d945b387db163e003c0058b67000600b45b18001000a2dac089808d07ce004c344887d0a0205cc16287db163e0d3408f800d00fe057c356800702ce096436b81c900820072003c00316d601fc3ed8b1f0012001a007c01100fd00360058111021a2d9c001800516d60b1408d8450800b003403f400196ce00b45b28b3d00162d9c0018b690fb62c7c0088015000221f4344866b005e1ab44d6400196ce1f6c58f800310fa1f3412f800b00220d3400089eb001e00140148006802b02e4005401380162d9c3ed8b1f167a00344f78b6b016a04a2006cb670fb62c7c4f7800c8013041c02a40038012000a008c0090065) (ReplayFast.packedGroup 0 0x3))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 11, ReplayFast.get4 done.1 0] = [0x408a00400100000804000a000000000000000088020000460000000000000, 0x808a00400100000804000a000000000000000088020000460000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x408a00400100000804000a000000000000000088020000460000000000000, 0x808a00400100000804000a000000000000000088020000460000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 11
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a00400100000804000a000000000000000088020000460000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x408a00400100000804000a000000000000000088020000460000000000000 (by simp)
  refine peel_all [53, 54, 58, 77, 87, 91, 157, 159, 174, 183, 204, 218, 229, 231, 235, 242] 0x408a00400100000804000a000000000000000088020000460000000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a00400100000804000a000000000000000088020000460000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808a00400100000804000a000000000000000088020000460000000000000 (by simp)
  refine peel_all [53, 54, 58, 77, 87, 91, 157, 159, 174, 183, 204, 218, 229, 231, 235, 243] 0x808a00400100000804000a000000000000000088020000460000000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
