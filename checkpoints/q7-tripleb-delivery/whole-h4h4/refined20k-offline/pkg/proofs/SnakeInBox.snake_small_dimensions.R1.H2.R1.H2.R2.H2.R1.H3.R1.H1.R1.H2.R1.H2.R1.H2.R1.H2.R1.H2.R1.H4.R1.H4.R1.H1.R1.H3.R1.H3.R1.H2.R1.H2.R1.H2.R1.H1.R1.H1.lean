import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c2344678c9)) (.fork (leaf 0x1b61742d84b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021842e821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x10a177) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbfd782ee)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x10e18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb6d66234)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b826)) (leaf 0x38c3986b0ce19031c43046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xd219c31827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12f8ae)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233464851)) (.fork (leaf 0xf616c2581b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xee15c1b817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x85)) (.fork (leaf 0x11218f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2d857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161f7)) (.fork (leaf 0x15626c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c8a8)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xcad8e240)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2644a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234467891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x131832))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xba1540e815)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140850))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043e871) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3544a855)) (.fork (leaf 0xd619c31843) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e80c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf15db256)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce19c31827) (leaf 0x11562326a))) (.fork (.fork (leaf 0x108139) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca29451825) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe45c124e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61dc39833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120810)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xff5f725e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e234466851)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd45a1246)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0x1d61b43582b) (leaf 0x139842))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x107163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb024a)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf55e3258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x109145) (leaf 0x121892)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c64851)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f861) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba35462855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a869) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c63867)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635469893)) (.fork (leaf 0xc21742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb7d68236)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf05d9256)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61dc39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc7d8830e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfedf625e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234466851)) (.fork (leaf 0x1b616c2581b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11a804)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe05b9370)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x87)) (.fork (leaf 0x12223c46889) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2444688b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x10f1a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5388)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x105145) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x20220430841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be3646b857)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c638a7)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12e8ac)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1111f7)) (.fork (leaf 0x13623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf25dd256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10617b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128820)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1742d855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd55a3246)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5d64234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d53a8)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1a433863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc658523e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5b036)) (.fork (leaf 0x14224446889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e636c69853)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10d1ef)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3a473867)) (.fork (leaf 0xde1ac3384f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44680d) (leaf 0x14a864))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12d82a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21c434867) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c738c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10e1e9)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcdd94242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e2344678c9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d21e434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x129822)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469855)) (.fork (leaf 0x1021842c851) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc05792f0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11518d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc33857) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846e8a1)) (.fork (leaf 0xd618c2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11b806)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd219c23827) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc758730c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61b43584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61cc35863)) (.fork (leaf 0x15629451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b924c)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7)) (.fork (leaf 0x11518f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c69853)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10a16d) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf3de0258)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43a86d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe65c5250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x103145) (leaf 0xcb58f240)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c48851)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea1541a815)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x104169) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x20220438861) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xd619c31823) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12e82c)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xc217c2d857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x15623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe45c1380)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233448851)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd4da2246)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc35863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb5563234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee5d5254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1a433863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1662ac51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe25bd24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfcdf225c)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e636c69893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe75c7250)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234467891)) (.fork (leaf 0x1b617c2d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043e879) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0xe61ac33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434859) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdd5b3364)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc778df)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11e23445883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe3dc037e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc8589310)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234466891)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4758cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123896)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xed5d3254)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x105163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1d439863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4e01c)) (.fork (leaf 0x14224447889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf03de)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf4de2258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe6dc6250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239464869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x107145) (leaf 0x121812)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1b616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b435863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe619c31823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac33863)) (.fork (leaf 0x1101a1) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c436869) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f23c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5)) (.fork (leaf 0x10d18f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43582d) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c828)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xca58d240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2644a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x141852))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61ac3184b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6565234)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeedd63aa)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0xd219c31847) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x6704e)) (.fork (leaf 0x16224446889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12f82e)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ba35469855)) (.fork (leaf 0x10aa13) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1121ef)) (.fork (leaf 0x108177) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdc5b1360)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbf57723a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c678c7)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1101e9)) (.fork (leaf 0x1e61cc29833) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xce595242)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac723442391c2237c4f74417912e10ec4ef4411852228bc14643fd93be12f41ab43fb8f160bc21fbc9df09860d5a1f8c9db072a0fb4265891f12210fb64ed84c307290fae72182ab1c890fa637186e104dd0f3e36f86dd04dd06ee0dd89da879b223443643cb8ff21fec4f742df85be27821e4c78912ea22aa1ddc471147e11ca1dcc9dd0db62664380435986b2277a1dbc6db13c50ece1618296875f052423543a193ba04f4123439d83ba0a5a1ccc3e507c209c21cac1b513b50e4e3a7875113dd0e464b389e2871f275c04482a301d90e2e3fe87f704e90e262dd87fd0f850e1e082810704e10dfe1c1837f04d10e167328e7485b30b64652438185b2328a1bec2d919410de616c8c9e86bb0b6464e41fd83fa2eea1a7c1fd17710d360fe8bb6869707f45da434983fa2eca0a6c14d17590d1e0a68baa868b05345d44343829a2e9a1a0c14d17490b361668b8e867f0b345c6433d859a2e2a193c2cd17110c961668b8686470b84597432185c22cb218fc2e116550c761708b28863707ec58642db85b62bf218cc2db15f50b7616e8aee85c70b7457642cf95be0b8c1678ad0862f0b8c566431593aa1e82187c9d10ce50bc64e782f08077273c01d42ff910e21a217dc61b0e850bde4ef84bd05d30c341a842e78f0a238c45740a9815209a2172ccb719720b7e3cf830f13bd0b6664c800119350b56409881713dd0b460d889da81172c140458b06813f181404f89dc859b2e0c1408b84829b2e845d1814b93b6052c0a689dd0d022782165cb91143e2e4a15fcbbd177e0ade0c289da83fb2ebc1448bb081eb03d45ac400b80162da45ac82b700160b4c1708b6903fa2c7c5978b4100162dac5a48b52856f2ccc50b8b3483fb2d6458a8a0f162d002e17281fd05c22cc41698b2305be2c4c16d8b0305960afc16682d105aa0adc0058e731ce22a4a005c00b15410ade15b8aae85ab0b5455c42d185a22b1a166c2cd15ad0afe15f8ae685970b6457a41fd85c20b4c0fd82db05ba2d145a38b35165e2c7c5908b17161e2bf457782e7059e0b2c5678ad115962afc0fe8abc85cf2b7c3138ada85cb2d245ab42e385c62aec13d8abc85c70b2c55f42e1964a0a1459342d383f60b7c58841fb85c20b8c16982cf05962b845718adb159e2b445658abf03f62af2171c2dd15e10b8616d8afe85bf0b7c16e82d915e50b7e16d8b0085bb2ba40018aea85b72bdc13f8af885b30afc1698ae4857f0b3415f8ad4859b0b441668ac485a30b541688ab685ab0b5416c8e711cde2a4216cc00b153d0b5615b8aac85a70afc1678ad2857f0b3415f8ac2859b0b441668ab485a30b441698e6f1cda2a3a169c00b15390b4615b8aaa859f0afc1658ac0857f0b3415f8ab2859b0b341678e6d1cd62a32167c00b15350b3615b8aa885970afc55882cb059a39a47338a88859b002c54b42cb856e2a9215fc2bf059639ac7348a8a8597002c54c42bf954e0ade4e98aa28017273c54a40098012296c00542ad8012296400542ab8012295c00542a980122954005429b801229340054007801228ec0054005800a27fc0034289800a27f40034285800a27ec0034003800a27e40034001800227dc0014281800227d4001427f800227cc001427b800227c4001427593aa27444f5427193a6273c4f4426f93a227544f34269939e274c4f24267938a002a132c9bf0015095e4da800a84ab26cc005423b9292002a11ac947001508ce4a2800a8463226c005422b8f66001a113c7b1000d08963b98002843f1a3400342118d12001a107c687000d083632d80028417196400142098ca6000a103c609000d08162f58002840316c400141ff8b5e000a0fec5a9000507ee2d3800283ef001c2d2800483e3001c2d1800483db001c2d0800483d3001c2ce800483c7001c2cd800483b7000c2cc800083b3000c2cb8000835b000c2ca8000834f000c2c98000832f000c2c880008313000c2c78000830f00242c4800a82f700242c3800a82cb15ec00441638af200220b0c5710011057e2a4800882bb151c004415b89a200220acc4430011055e193800482ab0c940024153864600120a8c3210009053e18f800482730c7400241378632001209ac317000904b618a8004824f0ba4000412585ce0002091c2e5000104861718000823f0b84000410385be0002080c2dd0001039616d800081c70b6400040df85aa002206cc2d10011035e0b28004817f058c00240bb82c2001205cc15f000902de0ae8004816b056c00240b382b20012058c157000902be0aa8004815b054c00240ab824e0002054c1250001029e0918000814b048400040a381760012050c0b90009025e05b8004811b02d4002407b8166001203ac0b1000901ce057800480e302b4002406f81560012036c0a9000901ae03a800080d301cc000406780e20002032c06f0001018e036800080c301a4002405f80ce001202ec0650009016e031800480b30184002405780be0012027c05d0009012602d800480830164002402f80ae0012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x396a191c3231cc50e161c284ff09f6396227fc3231cc111162228e1b09fe3842222c4451c4913ce2798e1909fe383a279c4451c450e061c085011b3d0e0614d8dac86fb0df42808d9c86fb0a6c6d5437986f214046cc43798536369a1a6c34d06f20b9466143798a0633421a6ccd319b90d2e1a5834d05ca33021a6c503199d0d2e6698cda868b0d141a582e5197d0d2e2818ccc868b334c66c434386860d141728cbc868b140c665434399a6335a16cc2d90686147c64443438a0a325a193c381064e147c64343278a0a325218ec37d063a147c642431d8a0a324a18cc3790632147c64143198a0a324218bc317069a031c5cc8344862f0afc5e242e385c60d2c1a18327172d0b8e15f8bc281170c74279808b06320b8c18b85068afb00e44eb4129850205fc0a1812889df00043cc877889b309fc03e807689af000427744d5849a04c426b84d0888f0a0422344cd84fe133225bc4d913c5124e4ee813d092511e613f807f06f601da154c28102fa0514094400980122722115c99713c2266c4ce83af13b9089e113822b0f85035625b82a908f20d8426a408181aa09fc04c837b03ce0202037c06f01420f522bdc3db141a0f522bcc86b14ce21c20cfc28f144e0a4a0cec9d9033a28740cf445788ae278a05ec285017911ae23589e08aef1c0c4ee457580021de22b9c8dd13c115c646b89e0855b0ab42ba40ed81da275a175c00105d515be14081288adb09fc03b40e781ce275a078c0f113ad03a607489d681d703ac4eb40ef81de275a018c27b006106de0db89da86530014194456988da278223ac47513c111ce23989e088e311c44f041678512059a2b2c2a909a906ce0d989da8347068c4ec4563833a27620ccc19913b115860cf89d8834306844ec455985021972120c24113b9090e12189dc847f08fc4ee42d7800e0b5a122c24513b90d4e1a989de8aaf1ad44ec454f8d5e27621adc35b13bd0d461a889de8a9b259c4f1454b801227222a4c96113c5151e4b489e28a5b25944f1447f92c6278a19ec0090b050b7623c847f13d900e601c85bd13b1031e19e80c716ee2de45b78b6d1692275c0868b5916ba2d3416e831f9666187c59a40c7863e2d6429689d716922d3416e8b33018e2cd20cdc19b13b11516196833304d1150e4f0853313c205240fe454193b605fc0a182d08a7f00242ae85828a0f141c56e431f863e2d8227ec4fd1c7114ee27e8e368a5b0c7c5b1408b81162c22279c4f3163114ae4ee809d058e08f2188c9df0622131424c45299c2624d470a452798861c5462245259ab2215c6ad452398861c6c62245218f8e1f1449289d90072275a28fcc7f058231f228ccc5118a6310c6228c37147230ba28bcd090ffe342a28ac9d701d2284c073451380020ddc2774511861a11d2287c9dd0a66025411e450d923a242a285c41f085221aa0dcc1b913b51426299823c89bf05e4150829486af130c0b784aa864316e43df431b8d261a6413742c185821d944ee42e1854a0a3a169c9d902660abc0cd42cd86ae277a165c69b0d3a09ba0fec4c509bd07ee13d85b2826704cc33889d8815702ac0928268829b0f8c1ef89ec81eb34241b68d0a80170b2c28481fd029a0b6c5cf82cd06420c6c00581fb05a60b845bf8b6d17022ccc5a480f516662db458280db13ad03d65868b2101ea2cd45b78625162d03d65978b1d165a2d0c5a980f516c90c6e18d8b3d16922d42190cb4906422d4c5b3800b1701142615f8bc885972f745ed850917960b2c5e6450985b62e6c1a3834f067f0afc5e342db867e142418f8b6705b60c845aa450996fa0c7c5b08b5916f62dbc50d8b6c863f0b6c5a48b5085bb0b3c59c42db859e0c6c59f42cf863e142428582db05ba141c167450b81162c2a284c4f31635141e2838ad90b962b6a283c9df13b62b6c02a8ad88a0b322c0038c8c8a0733140028cc68a03364c20b8d9489ff382c4938e0889fb38d426e8e3289f739541568e56864739740048e5e86430c6c5a1832309e60b4c58f431b864213ec045831a89f713cc58e42e599720b944f08313196d08f611e89dc89f304fc0df81b889ef276c0e180470729098e6218263188913d64f183cf12c113ce58a809f162d02060408076836b278c4b441b193b606c405781b489e3278c4bb86cb12cd13be183832d05d513b64f184d889d722643d444e99bce11f46f444e7915e29f445844e593ba14cc0a0846f93ba11bc271c09504e105064ee81410925091e12389dc89c3278c4cb896089bf0c3423544dd92f2278a26dc1df03c209a226cc97512d1135e505821a89a727640b789d9026206fc0d044d1849a04c410e44cf8a36094410c44cd83c201da25cc0c9019a09a2251c4ad095e27b224cc9df082e0d6a24ac811103609d2103c633040e18ba249c24d048911be11e8243016211a6127827088cf022407444659bce239c6f444639236242a230c475144611ba22fc62110d1117635f86c313dd116e057827088b338ec29c8e3c88af306437486f112c511563e682250f85114e51081b6806700cc4eb435586aa277a228cbf9181d113e6218253188911364ed81bb14460e52223c6650cb9111670e82a91c3d110e519828e8883199413743e79ab20f9c6ad43cb931a26541e5443d9a5a350214dcda10536368a21ace3f086910ee4ef84c306a90fae1f58e48886b)) (q (ReplayFast.packedGroup 6 0x8fa37cc1330cde087237bc5e911611bce0c182bd05291bc66f386b31bd11bbe045863917c20d022e2c88710e516d643b886a83f717142da81fa8ddb020c127821c8dd705240dc41f98d961b444ee81f90dd30af414b46dd99ea346436cccfd19be339a35fcbf30cc61afc4ec46d79a2a337c2c246bd87d614ec21a86bc8d9f247c31e46cd91ce121c4f046c9882e22341a846c78986132c35cc91b1221163e134812f04390c4624c831105bd002e31c858f0d8e2f7c36286b900151b1e18b800a8d8b198c5e54639972204cc5c945298a52278431c89da8117022c4eb464f8c9e275a35ece5306451ae616d80c6895712f425546b793ae0334152803501d11ad64f0830d008b12f42354033808a00cc01841fd83fa2782359c8f911ee09d2358c425084e27b2357c183030a242a356c87b083e15e2355c9d70bfa1952354c09f0c060f52353c41711120f6a263c4c7097e2442086cb6f021a2db234dc0510d2322344ef468f883e1062346c77f1155034e06980d110d51a2e30a861904dd1a2601a80308d0f266c29a83da8d0b2654004468383060b0c20842ef93b601444ed84c502920604168409185de246c4554079812201e2340c36304e1190e15e864283ab2fcc0ea8bf48cff310c38f8c448cfb2f841ae46799a7219de6a68d62859f2d241674385807203a208ac11505ad022e1c28039011519ce6738cfc8ce32fcc35e8bf48cd303b4074806f00ae09c2333cde711f237a2332c0ed00ae03a2331cbf3038e2fd21f9cd5907e6356a330cdc51bb5197e60c8c208cbb0b0c14845598636156232dcc430e463112004c9370011196648f890a8caf131c4ed41f586620cac13441f383e607d4134465583ca079c1344653994e1e2c6544651932e14dc4f0464f9b0610a46c245598cbe1562326c64d13c1044e5b78b6d02260464138464d86161182322cd3d0adb35446b3407980f215b2321c183051918fe02885de8c7b0c6c4854389924a0e2231dcddf1be518e670984c71c2918d62c5850107d614ec19f8435069d18b616e82708c571e5c3bf85748c53308461b4627923e2762108c8ab042222ca312c9dd0a66052429545f78bd217da309c0cb019e09a2308c2411442090a307c2bb0371183629a85488133027c04c862e823b047408d89ec8c1701f426d8269014a0852304c9dd049a04f42f24607813e027431746058866031420c4601857a0a622ffc5b903f517f601a8466871b05142b7407d871a032c03e45fb825e05a42b745f993ba093c04a82408bef22cc45887850cda09d22fac87510f2108a2f9c77f0ae917c629c85488bdf07240e783988bdb07cc09445eb84d2136c09445e991c6239413a45e792ee11fa2f2c9dd048a2844123445393b6114c1ca45e389ba11fa2f0c697123a244a233c9d7055e119a15dc2bb059227b22efc035019e05b401845dd86160baa2edc75d13b917660df81c30731066e0a1856e83330664512819a8baf068c2eac1bf038609c22e9c7590e8e0bea266c697123e242a230c46113c101f604d807d0999143634b850c8ba3278c4ba847e8b9f275c01c887b011203a22e6c7970ae907be0f7812f042903ae4eb80f1141203aa2e1c9e10a66051c23545c193ae044c04280ec8b7f37046eb43799b6636241bc45bd9abe35ca2ddcd351a9d162669a8d488b0f343c692458599c633e2282cce319fd140e28285028b07312462e45819892318a2bfc349186515ae60e8c328a7b307461c43418682303a13fc27f17d5147e5e88bea8a0f09fc5f2435d97a22f921a1c3190b12344218cc2e50a3e33ea172c2e506320d0c1ae8cae85cb0b94672431989fe0c642c38c7489ff13f42c28c5e89fb13ec2c18c4a89f70d242c08c3486930d242bf8c1e86930d042838c1086830afc1a48bfa857f09fc1a08be684ff0c9415f8bd280ef09fc064807f03ea01da245c9410ced10fe4de88fe85f310fc17c42f58a7a0bd21b9c56b09150b8e2b58372859f0b3c5ae82e309fe2dd2192c2cf064a13ec5af4445888a13f22c5c58b09f916de6f18df88b6737946fb45b19bc637da2d7cdbb1b9d16b66dd8dcc8b5735fc1c045a99aaa35b22d3cd571ad516966aa8d6a8b4734b46a145a19a0a346a2cfcd071a3516766838d1c8b370d3467742d998d20b622cccc6b05b1165e6208c548b2b30fc62a45939882315a2c8cc171851002e0058c068b1f002c60242cf8b1e0b3c59d458f966e2d3a191ce4d06450d3e7258322868f3934728433f9c963942063c0c717dd0c5e0638bec8017031c0058bf085b70c5c5ea40c78b1e0cfc1a78347018e0b6c5ce458f862e2f622c6c31717ad0c8e727832287d739041f544fd9c5e13f229dce2b0a75111670384448b17381422244f39c0613ca280ce0109e50e066c8838086fb363c1be429b9b1a0a6c2808d9a85370a6c6d4458999ee147e1728ce0869b32d41a6434b99660d2a1a2ccb10689140e656834285cb0d7428f850319560b9465d45038a06332228fccd319a90b6663d82d8864f31e4193431d98ee0c72282cc7306310d762c3835d0a0a31c428f8c808a0b1414647458798b6161662385839862160660d857f981a141e5fb834997c60d0615f8bce864b2dcc17142bf89fe0afc1a48341172a2dc419242bf857e2f0227fcb5b09f72cdc5a5408b9596022a1c2cac901150c8e1c2832309f6) (ReplayFast.packedGroup 6 0x852366c4850d9a09c2321c6f3142a190a360cbf30d822fd240ac44f18991d16366874490271a2c3b640f59a12342c07a86808e8f1d1c3a689ee901f001413a4745890a1d12406c9e1008a12f4405c0b308e9202625e84768e530fa43944045808a2782403c9e102921882128c251049627b2402c8770af1200e36986d504dd125668484951a1520064ef84c500a60d423fdc6190f651fe62f2824d08dd195e31e89e2856b31bc15a8c6c818f031c5f08be88997132c32b864793be24cc4f0464189ba25d41d4420d8c82191c13a4205840a083413743638ffe0d8c4ef474f89ba1532388c1df08961c422edc089055e085451682128b9f1f0c2e787c68843107c3a7441b85820a6420881dd0bb5106620c8421083627b209bc12d026e0eaa3f9c15702a20eaa3abc87710f61d5c0a783a48fe322b453d88b0838307140e089ec8fdf09c423480870fdb01d4046806d01791fae4888a7112111fa62b381830531110e06882a508860a423f1c9a10a951f764cc86cb12ee25aa3ecc2a10caa0a3a3bec77d0ae91f4e30f88688c03077430047cb854612e414747718ee209d23e4c08904291f1615180d1051d1ef66f784f28f77086c505821c8f6f021c13847b58396074c1cc47b3911221a23d8cc4304ba31121d6c3ab14160eb23d7c51d055918f64ba86528b2f247431e45938b2e164c6218c45187630bc51c8c2c8e2b0dd443446e990ee21ca12bc8ab04ae22ba329c9e308fe29e42a3460f83061ba22d7c14d13da146c1d345ad93b60f8c1ef85d90c1d0e061c085ae868b0e042d6431d863a0d1218bc3171801031e0638c028b5f1c542d7434d8e2a372a14dc29b1abe35e21a5c34b0ca60d346784791869633b238bc34b19d50a6e14d871686fb35f41be44cb8996276a15ac2b513ad1a260f486888ef71e443bd47ad93c607ac39147498ace0a8c06881830c01194636886970e920bea09dc0cd13ad04ae095813a848b266c4ee89970ca20912060c9e312ea258a026c04d01811d966f38de909d21d920bfc44b02fd11b626082c50a7d04d64f0813502aa11b235fc6bf17e9147e281851e8f57265c2a3452d933614b23d4c449089609a23d3c6d108fd1e964ba89e28f4735ec1be45378a6e151a0c0c1810063014401847a181a203ca344c5e90cda22b22c6c2a3043103be0778a1501cd0dae2c685ac818303040b6868886cf0d9c1b589ec80ab01544ed406d80da01c410c42f18f160bc23cfc9330bc11e6e6b187978e2e35dc14d479591e237a23c9cbf308ba2fd20ebcbf303ae2fd2308c61113b9023604680a3043101d603a809704311e3e3ae87428f1b008400f811313ad1e1e446886886d734241b58d0a8ef71dec2ba43679a1634241b387838a2e277a2decd09148a342a1b5c7ff06d6277a1bcc5bd06f105de446862e82e705cc0bb82688e171c2c4eb47818cde2474455477982a609c23bbc21500f6086a3bac9dd185a149c3b9cc37189911ce4f084bf08e228fc239410d93ae2d2408644f989f2276a234c24d08d1033e4eb841f13ae033c2fe47718cd622aa392cc43188a148c39289ee8217042408582dd070d1dbe30d876c8a33314c28c8c2d186d1db644488688ed70774267476993be0b3451e83548ecf265c25b467f8cfe196c13a4765890627b22b1c9d9054a158a3b0c05b00be039a3afc7151b911c9e04487568e13276c25f87270e1118864f084bf08d511ce4f084bf08e5121624288e713c10e36311862104dd05fe0bf838c8eaf21ec43b83a88eab1b6c4cd896a8ea70f5c51e83d48ea30eb450483a68e9f21ec43543ed93be276c02584c306aa01841f6474b92ea1cea3a2c6b3000609c239dc8ad14d222ca39ac14508d51cce3cd85748e63276c0db8a0303711cbe09782af04291cb61b489ec8d1b1a34137472b90f621dc1d24729932e25aa393c049037104ee09d81750add1c8e4cc85488e430dd4068842f0d1d02de10a80b704311c76084810b13d9172e0ab827080ab01542e589de864b025c03a8212821b0b3c192810d16b1185e30b86950b9317242ff464f8746291c1d24639911a186c434463590f6105c1ff88708c5b276c09f81bf036d02be4f0846b08ea02bc31645ab8f1615d216dc63917c2276c4ec8bcd0cc60b6c5f48bfc8a5314a431a458d8c9e16aa1bccdaf0c9e0de214dc64f0535140e31c858c85cb194c281408b8c72194c04582e519fd0d16329834489fb18e404584fd18c50d2e329834a8b37194c2cd43178c720c5a38dc63905b509fe045863904fd031e31c80c6863318e4329808b063115fe31c808b0afd13ee31c808b09f50d0e04586390ca60d0c6924507811618e428344ff8c72022c27f4719811618e427e8c5c868318e40458340857f18e404582be864b18e40458324859f18e404582ce869318e404583491871164600585908b1714a42c544458a521112279c52909e5140629485008b5f36bc2d745ad9b5e16b21bec64f06f90e063278d8107011c5e6d78db68e2b36bc6dc471393ae041c01b80f08e23051c2b746158c2a21a2387c17d030209a2122c9e102920912386c29514320a5a189c44f18a10b7e18982de8e1703bc50080ec8e1312fc0a282d08e0f053c138470598860984622470393c61b6c4cd85488e03183429986ff8db6277237ec2a3033d19e669883e70cf11bee4ee85330292))) (q (q (ReplayFast.packedGroup 6 0x1aa42dcd4d0f35138e1ed83d70602138a31dcc610639172e1ed80730b9513fe27f82e488b316c43af863b08b1216649986b890ab379c0a08de890a321dc439481f8b0a0ad23dec0d10c3e1e1a3dac60908dd1eb60ee87ad13b91c6615e89dc8e2310f42d2836a8e1307ac36d82a1051d1bfe16586f8836313cc0d846f383ba1bca1f7c3f304e235641f78d5a8df3246c48946d799ea33a467e86d68ddf01540dd46bd9be6376c3de81b0896f14e425b46b384a21792306c12f0e21161e29c854684bb310c12e8c448adf04bc2b7453b850a09d214ec29d0a530ae414844358a7610d218fc851063e1bba22cc4590a510ad669085868117214418f82b5011513f618f885109f9168e69085a2887b348421e427f863e09fa2bfc31f10a215fa27dc31f10a213ea283c31f0a0d13fe18f885109fd177618f88510e310d0618f885106810afe18f82be859f0c7c167445190a211421a4c851063e0d222c8c8510b21002e428800b182e30aa1f5c45907d510d622c843489cb348469444ab90a2305223bc85118250d0e6908d2a86330b2c48942a990a2348418f83190b0e16f41a141b188b2111435e417f889e30b20a0c6cd050a1aca037c4dd0112193a036c133115901ae6278c190ad501060448816805f278c04488590c1a1be437f84bd02fe0c3402080d101920a0c13c828b04da0a1c30e802f0e7a1b6c4ee814100d612f41868545028e16d44ed8709073211da035c4ab124e16d4035885b09720004289837707d206c4037406b828213941cc806b08ee276a035c4b906ee0bb42ee402f8c1a1be437f84bd02fe010406880c9050609e413682870c3a039c017854500d61a5c4ed89d90552051440f406b82fe246c30686f90dfe244c4ed81450d6a232c2a4402f90d21ecc25e830d111a1b2424c802f00da01ac05f80b3037101b620b882b07321dbc23f84dd10aa01b43da485b828e1c2242cc0d110f615e240fc18f03711ed609c82708c1b17bc30646ff850605fc14382790df21ed44f184b90112246c40389d912161bfc4ed873d08fe0ddc356864107321764025844c900f247434b890a8f6b1ed44038697025e2762403c90b123a04bc4ec47b58552276a0bfc28304da278c0bf89e30c3a049c08187b50dc611fc2e884dd011210841d247b580021ed4165874c82ff12e40528089102e02940bf89da8f4f1b342b446f981a2277c31c45fb8a66201a2e9c851063e141c22886c50681160612c89ec81bb028c42b40db8b020c72037c9d9006e039a020c0d113c6276c2e980dd01b60a0c136861d00821e1c4ef830d098a01bc1bb84b90e0211dc052881702fd11de0a282a908d611dc09988e70bf6276448e86f88edf278c4bb87a680df187406885b4808303444f185d30c3a01044ba885c8083034414382790082276c2e980dd01b60a0c30e83ab0752137442c881f0f161dbc48d8837098e0c2c08182ed00de09c4366885a90b312e442c813302fd21763c389df061a207c3538868903f17bc40f417f82fe1d3439e847e90b704fc23b48598b6a0eac3c5891b1155215e20b888907a5215626e83a3108e21aa3a6c91b12151be645788b10f1613741d143d586160f522e9c2870df221642e9827900821d341cc485382ae035c138474d817602c40dc40418082017422646f990a61a5c48e890a8ca3028402f87788ba7214c2e9891d0d2e242a21bc4370679174e30e885310b21ed413682790506036c42a86f910ba276c42b85e1111a277c1868885111e278c3ae891d0d2e1b6c32887430ba616343a684dd116222f4119885b08e9217630e80d10d2e2474141826d0df209e443689e31226276c42b875d0db619443a185d30b1a1d3426e854d116226544c6823310ea27ba42dc8f513dd216625f89da90af27740a485e490ab0a1c1368279050614d42f783e10a66277405080db09e22154138874f016d2156020805d0899214e13c82871236214c020805d0899214e4ec86ff07311ed6225844909711bfe4ed84c709f101ae03584768bdf14cc37f89e28b7b33cc2de8cf488b311642f789e11c76269c71e445988b227722f7ce3b0a6a38f228ccc3d0a3109862f787b502990976130825d04e105c60b889da90a330240f58c0a862727746178c3b06251b9e3af8dde8917122c373484f89aa2112426c5851097160c172407781360dec03b48498b120de2422c46904e2021c10e484387b228441ed484181a205ac15281f8907f30642278c210ee520f65b78b6d0c9619244f7483b88d21792123c469048d043618f810c902b308c61b881490731c5c6804837923622ca41ac1830c011dc609988aa820f275c0838770906702744154831863a3134630482f86ee09a2416c0bb04e120ae1e88a4707a50e76150839c904f209c2a4482983ba1c3218ec2b506390b9615a82e4864f0ad41934599856a166216cc2b505b10c6615a831886870ad41a1482794ea151a17ec4dd0a8d0bae1bb82fd05d520964998910851b0af4146477193ae00dc0754239882e1a9c0398778846f08e411b82d083f7052423b406b827e276a032c06500d60f420d8c08903f606c402a85fe83631e2c19085b90c2e10a43e181b10ed21d841b18811073209c432082850ee1208e058827090430154168407387b601cc1e8481f8a6a153240ec2a10c01197e62885190a4e197a40bc4dd12ee) (ReplayFast.packedGroup 6 0xb0c27b45518f161f0a050c551055901fe20f807f0cf61c2c1d480a10e0d11c63f9813708e119ee20f807f0749156633d85588fd30a8c3f4495d93b6060c26182bd0643114c0dc804b0641256e130845292b306e402482d092af22344344087810e25561f283a892a707ac36d86d109a227724a8c417085e21a24a7c9df00961d843cc4247848e27724a6c66f12ee22c232cc6970cb1252e49987ea9293077415084d49017277c20b8499140a0d62235c80b08d51cce3bf87328723278c36589990721251e4ef84bd06120d42292c5251a6120364f0830d10192516035863a928335943cb493f8cca0e6222dc06108b524f61af8250833b067413847c9855e1f22398c9db0baa09c409f873089df09bc277493993ae06fc2ea8387126b021438548a9924e22a2497c1bf027a06e2494c9db098605bc49189db12520e62441c88310d924a609e85ac9247276c0b784c308a124664eb82af006e14523dfc91b0f7d245e4eb8085084a0444073470f8e1e00c233ec50313b62f845f4867c8cbf30841898c3d0cbd01ee051807b074d2456137868b0bfd24461bb830b0af502f61f28093020a02f21a4c42f061a01ca035c10d0a062fa444a8c23069201ac0bf490f88961124309490d93c20c2c22485fa920f247448548a993b2070c01b88a8811f277426d8469011d22d627d88b48bbb30bc2ee41a183422762468ccdf11a11e664ef835314860d620eac7990be507365f98bf513b607540e6472393c61b6c39149058db61522481c3750af122fe4f189970a9122761cc875091270c6c489481583d61bf2228c1c30096114a18ec5550abe27b20bfc10d0a062fa444a835d08a21fe460c84fb063a05fc06d477d89e620546f8474b8f62207210fc21f065e186c2da472d93c625d423f468187d217c2284c9dd0292142231bc58106be0962308c36d0d0109164f1847f0a8e07ac1224099813211e21b2c43d0b490c8609e8270811f023c308426388d20d94128425998863114131825d04b20d94396421f913a249443b87890642130c21789e30c7a25d439d847f0a8e1d2c0f583e90a6a18dc2f9804b043d1d2e4f1878909da03043a588bf0efa0fa2324cb6f0c922db231bc9dd13c20c340a488930ad115de234857704e107ee29981fa8c6318dc532863083f70c340fd490193c625d432948ff858e2772296c9e30db614b20e6c1cd04e1234e0a888d291fb045c138447d890611f44f648f98c36222437448d3825a15a23b3c9e30ecd1e5605c821284bf02cc05f873084b7097c12d8270849311a4124467d8cfa1b1444a457d8f2a379a01dc57d0075020e04180f08fdb04b409c82cc8aef020c3f6421f85be234c1a8420f841e087c2bb462f829e11a22b0c05500a618ba22cc4590e2e158244ec61b113923ae096813909311dce61087730c7519f628f867d08ed073e096813906a507260e481cf04e10c6648d831891d3313419348a18e2e22822b0cd010ac122ee45d80da8fd319543f448dd93c61b6c4cc854c91b710b40e048d99a2e0d0a46bc84b0a4e166a46ac7890f7d234e3e787c691a3277c6798517103d0fce07a828509290d1e32a87ca800719fc001825c86470d1c191437987e60de245ac0db116a0c7233bc2bd0ced19160978128888705e4221456f8f2234020cec0370339158668b856085130a2424a417582ea15ba306c5f304dd11360ba860c869f12ac322433f867e0d3a106cb6f041a2db20c6c18d08992336167835c91433404429cd17095504765b7811d16d920566de85be8ff33064610853d1141168e6a98d668b37306427d884b02fe17722c0cc43188a098c2c045999bce1d146f4434b8b320d2a16cc2d9069514e62cc859a87d70b642cd434787d60d1a19fc3eb067d0d0e1a185a289570d0c69e4317862e12aa063c0c709550c9e633832688ef2ffc23b45358a6a27844d3853913b91d263fc89dc8473222411c45fb8bf62782344c1ed0d110f761f2853306ea10bc04a830d07b918f631e89e28dcb07743a444fd83d61b92175c2ed05d50eee1dd89e08257112c095431585be0c52187c133061d01ae27e806a8aff028c4294205902a01aa100c20104090b962bf82e4915b21dc2e2481d96de2db4456811282db05ac40e416982da05a413445dd8bba0b92464c087017920a662680da89fb232440a431d89fa0c7233bc2a1105119162d28d5106d6359c3d184599ba227846de846508b1160e228853c8aff15fc22785828ac30d0c32287a286fb19dc1be41a1834228042b042db85b611da272cd1509c9232645a8c4c918f276c5f086630551225e44b83da90fb2dbc5b6887d0225230e09988b0917721bc2b54289851203d245ac527185d22b6002820c9153068c09988aa869b0d346ef48a793b62f8433184fa90df2f344ec89db17c2198c43748a599fa2202451c65505312286035844f1899227e26586b8913b21dc435439d857a0e7244dcc65064d22666f386cd1bd1225e03980610ef122565fe8476912717e436648918c7a278a445c0950491220668984e490ff187c2da487d85120832437c35d08a1219e43b8578847f28b411f452b93ba077c0a1852a842f085c50e821890c71144611486188a215aa42fc37509c70e64271484d857a1c3215ac84d0569217668984e51a711b5e36b84e48eeb0974002867e80d7308c6168775186e)) (q (ReplayFast.packedGroup 6 0x25406e8242843706fc4ed413b91e620aa013c0270996126c35c41219a620f9c1a740ad8a6a18fa013c0270192275a024c2951191009e0138121048e167c4f0802702420c040568287050609b413c80a70276086c02442478972275a0c8c59f13c20a1c14182790fba064210dc99909e104ee05280a712b21ddc26e874f11ba1d22056c287050609e436d89dd027602b4134419188b22552093c28704f21b8c39e8821122904960dd81910eed012641d89dc804f09b4143828b04f2012414a80270a6a1522056c0a71075012601385350e1627744bd8a11124e105c143828304da09e44468049004e14d4093863f130e275a024c84307ca0f840568399024a0f841f2839900920c82092c35300c20c82056c9dd003609340568246804f18742cf89e104361c8c4ee8927111a09e41458417067a0a0c4ed839f094a04941ad87b5092623ac0a9836106be08e409385b5004e275c05384210112257c28e83a2873f167c4f0872313ba1d34493841712f60a1c13c873d0d2e11fc4ec867b113e138c093898713ad086e06889d6815b02b410d839f0439009e20b8269111a00ac013459f805e275a091c04f04e1039609180e50e5516762ce859f0b7a340244ec05309860d42377c78b0f7d080e4ec82af04ba00dc101446185da1bba1aec10d06b90e1e0a482d082170e1c085830508c11bbe011801d1139175e3c288e312d5148637785208407276462187050406175a4c4cbe911290bf6044821905f923ce29a85488c8f0c141808646852b07ac36d829491df113413448b398763142411c8ef11e627ba398c36906a50f5e4ef8cf30a2e2292051c07101460f5a013c02706a113de27b873080df25d403747b9915e1ee445947f58fea20da05ac271104602d2165c2cb0e9914ee360853a930f0a0c13684b9014a01024b1c37512c121be60c844f09fd20ee4ac883a8e232f844ed89d9179a258a2a6c6db0a99150626e80890749081628180c7001619f461385930a7233d44ef8d6f13b636f44ec886f037e03d44bc8711040904964ed89df09860a1c13c804b12b21504092895d93b6277c2618019003a012c4ae845b0ed126162ea81ba930713742a349819236244a4bfc133115d25f64ee86db13321532493c9270c3a21a2493c0d113ad1cee29a854c837f04f40df81ba88b3179412789dc840b2784713820508b110ae0a1819b032206e20dec42b1085066602581c3037902d605a821a80db01b439d88b3124e0662168c9db098a0b4208cc11901cd1dde3bb882d043525ee30e89d701a21db24bcc9df19ea03d42d0497393c61b8c270496f80aa132c168496b916629ac45749699236242a49ac93513c50e8612683a092c7198c0bf485f885e217a3a7c5350e9d255641685e4824b04940158268928b247c49f471d84c20c8205ac0b5015a06ea059c0bf016606ea33dc9db038619ea085c10b08f6120438e46f7810a25522b1c2710baa00dc2b146ef94f61f02201c40310f615e22a7ca6f0a9d18c621386f6875f1b3441b411b926627844ed830b075d04260cf89da81bf042408d80df0dde18c20ddc9db037228140dd493f8d2e242a29dc6710a7607323c7c6db0f1d0ab615b869713b60af414b42a7854e0ab249dc13f04e111661938458926b25dc23f404d866e0132484c4b5098227b246ac93f075123264cc854c9003277c21c830d100120966e888bd1ba51fee43b88d48ff305c426584508483027c3018240840b1fe41028977072230ba335c66b04e91fd645787b9826601023cec375010d08fe11f823c8d1f0a8c32a8296831306243fd41ff8f2e0f9c6b1419786ea1a3a0c4c8870312069c0cb868b10e506263ce888703fe276c0c4856713ae03444cb88150a9107fe41289330f7224240ff87f48313069c0c483188d2b01042a345ff8d2a17fa39fc09511910f6630f873f052d0ee642183d913ba027c3ae83b88dd3223437448b593ae0e1c49a82708ab7156c45a46eb93b612fc37548b588620cf22e1c9e1061a170a3ffc1dd05461bb208fc30d023d1fa626584bd0fd51c3e0f881ed0419196e227865b13b90c5e18b8bf3018e1c6c5e68bcb14562fd21b8c9df0ffe0dc2258c927096101fe03f89d68ab303443f443218642276a047c015011d0d0645a817e835b06b42ac406b868201aa008c0110e1d24be1a0894488a311444ed489f925e276a0fdc4c503f519160ef864490b3132c49d463f92d2278a05ec0850179189e198863e88271eac4f143d3803a00640e6428d8046007c0e6411f8a660f4a016c02d13b6104c20a828d12c6104c20a811e851b0a34357816b0c4d047e32c89d902da276a016c963023e00b41988029113e21644ef489f93b627840a482bd113e0b4208fc4db12c6276c08f81250656277c35c83af899624cc4f08533075d259e01c80e88df324cc37c496589ba25dc044872e863324cc18c496393b61b944eb412d87c20eb409683d892c30e6442140a9824a00b4054404f86b6013c1a8495f8e4609442f24199833227622fbc9770bed241648289e2904720b41f68822905b06e44ac882c86b3277c1ac8a0506b51ebe04483a5075202dc0a78576836337bc71381b08887159c22146f7895e1eba35ecdbd0d79059e12681bf02cd19ae33586f68d7b371435e470b8da225dc2a646bd93c2374423286bc8cf7012c1ca44f793b6) (ReplayFast.packedGroup 6 0x18ee2ab83130f72198c5e585030c751ee6431863a8f5715bc3ca471f99ce1c7a3d3c8630b05164661085908f330cbc32c471f8c621c7a385c41700aa1f9c385427583d207b40fb82748f2f009c62c449390f6107c438446f8a6a124c23747958db212aa3c8c44f1061041660c86b48107275c0828082881f103c6b74407882e101c434478f898a276a200c87b080221aa27dc4fb1832197a2fbcce70bed042e08589e08a0b33a428247839a7221dc698477786f620ba3a7c0d70f291d2649887e28cbb030c32e45e78bce278a149c29714520a4a2e6c77f0b991cfe6f388f51bd103d607a87828e3b236438e83428e570c34299843910651c8e46688608e4314ec430471f90a612ac38ec5bd19f90b361668a4106a51c5e30d87b28e170c043cc4033831600ca37dc89b10711ba64eb841f08cd189646087a688ef277404e8625145a1bea086c10d08ee2f841ae46dd90c220a235ec7f3026e15a233dc67b13b50a0e4cc82828d6b160c418856b0d13113c3224683912a1b14167467d885e007418089628cf70f941f0871c8cf32184362851e8737277c180839a8cef05ac33b430988920c24022426384c60da4234464b91360932131c93d04c50c4e2b183128c8f0d7443041b98f1221dc3e3404793b606e41ca813f008e0e62322cc2d10c110ce20b843310d118ee4ee8c2f089e164661b88e8859f0b3c23b8be111990f6e281886307b62f2a06dc59101b5161629e85630b260c4c2c2427f8aae09fa255cd1909550d0e68c83428b3b1e442ce46318f22340a30ec7170b3917de38b8d02864f313c193456b989e18ea18bc3171849002e18b800a818f031c6124563818e309a29ec0c700150c7e18f853c8a3f0c7c2b54503863e308a086c10d0a3d0d060868502859f0b3c28f40df82d6158a06cc0d901bd023e00c808e80d701ac1a04279865e09e22f6c7ab13c5012600f804887430e844ee454192ea1502159c2b30c610f660f583d8835b076c0d640ef81de275a2eec82713c503fe02a82c101fe18ca2e9c87510d9167e49380270d21036e2c980da8b0b226c16c40db81b60b622acc91f1215155e16785028a9f2774617844f116513ee4ee8c2d0a4e22ca278c105010a03ca276c3171832002c612859285630ac44ec44d792661ae2214c4fb09ad06365b7864b16d9041e4ed88b512720b1c0838047031903b64eb842901d9139644e89de89af235c2ee407f80fe107c33244cf81121cba24dc7c30f821e2c395433d89820cf2242c87910d9116630d86e88857113c425442381861a0a13ac9770bee09d453d8688883b379c6f488f7090a14ec4ec83db8cc6276a1dcc24f07ca1cfa1cfc9e1121a23ba1cdc9df06c20d6a1abc88109ca16f42c2434f90960c861e986c10ee90ac62a7855681431474158841d01410ba615784d0852b159c3e2428b93c21ea435a42878112133a141c3cf0a9109e62b3872084db0e64138864707b5094e38f825313b909362ce8cdf0e2d091e0f381e5002312e41348545006a0042121c9dd0bca11a4102c361127906fe4ef842f05d1064632a84d8824f0b0c2ac412582d60eca06ec9df060e0372090c30709860376196835081b7197c44d40c993b605ac0df40b5911a1852024c01900421fba013c9e30092167c4f08b4913ae030c5ac810d13b62f8433e80b5009224742cf89e1004e275c06e80c9019a0a0c136896d11c21ee4458878b0266144c09340b5840a2394471820d0ba6389c05a89710a8e22dc2f040b59692043428180c7184e275c061861d00921a5c0688927110a223c2cf89e111be1d1c3c78313185e277447288e3041a002c2c9812512f635146e88b59111a33d406e8d6f024234c41f384651b7a1e4c21187590e861b4441f8c19064e113c2b5834b01b61e442ce8d01087a1b742d284ab06d635442d88d670f461d7c6ef86bd0f2e19e436b80b50321081606e89d701a2276c024891d0b3e278401380c9019a0a0c13687b90f16144c1028133116201bc43d8578840b01040934191979621ba093c5eb11ba2772092c049123a1a5c2cf89e1004e275c06e80c9050609b452185450bc2034c49589db10f204944c5896d11c2230c34a41258502249c442888f0c3a1d1c4f7878f0eb227743a185ed0286049c2f9877f117225fa090c21f13b501264ec89d70b3e278406e80c9004e0a1c141826d04f20a2c05a854512ca01244ed864513b902d6145859f13c2275c4ed80dd004e0d5c1438279098619ec493888d082e25ec141826d016a03742cf89e113ae276c2618027050e0a0c13682790516259421589dd009102d625c830706ee135c175812113ba04941f2839b016a25dc4be412584da0a1c1458279052a167c4f08927082e0a0c4bd83b907b6052c3a78191024904861bb8307095e12b4494884281bb167c4f0828704da09e414580dd13c60a544cc854881bb043428180c70016275c33e8c270b2603442cf8dfb124e22346b7897b1a8a0a2c4ee8c2f0626037429a89e31c4e13b43858c19107e113c193834b0242251445d40dd821a140c06389d70cfa309c18989dd1bf6249c068888d0b3e25ec6a28287050609e4145861d13c6337c2da89451a6227641f3824301ba0812121c9dd13b60a1c1418279060e0c0425c814308b22612090cd3119ea1e442ce8d01087a1b746de8120804f009c4f140dd93ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2f84294455b9a8a0f9c2b64105820a198c086452f8cbe1892294c6630c8d0ad66a287e283c7215444c81e90e0a0ad2094c59903c604a20b3c13d02cd096e6e9825a86cf278c4cb89750c7d096e1a68dbd0ebd085e0fb87ef06ce096c28d87bb042e04c43db452583ee096a0a3c533066615140a3828a8a3321b448186a68a1f278418684c50ad114263cd852503fd0df66a283e706f9130634e890a83ff16ec0ff445787ce168a0b3c13102cd10c610b83a90c5e0e92150c2a1004e20d2215c92710690e4e4ed81c3009606da1c8c01907210d3e60c8bcb185a147c4ee89d9069e166a1c8c9dd004217e451087b4870f13041c3433d93ba0af40ee860884b71fbc12d836683331b9c0cc43318fae1f02193c2a102d6068a0dfc9df098a014419881be862714cc0ee82bd0292093c445410d98322f2c0868c2113b2041c15f88310e0a306435a88310cb619c2177cce71a720fcc452412585420492172cc19059e308415f81070d6a20c40eb858084eb01d4138423d90a61e540fb87ef04ba20c210dc8e90d120c9a0fdc6911a7107e6218833c833337140cc41f38ca627720e3cdc7033106c66f981b08333374c2db8ddb1bea1114191877d086904a660c841d0de2218432d884a819308441c540118022278c28782a502d61744420887f03f100464f189770d960af441387b3002203244f08391012a143c152816b0bce151c0f581f90a6a08f4066852f0ba5032604a89e30a12179a008c76f0a1e1b2c4f18977104e1ecc0648199057a05ac10d892304e200446e884651b7a110c6b783e71a8a34c43b18c59054a130c0948bcd0e360e4416d858512f210f42d2836b0b620c4c44d8275103a33d407a8be1185e198c2f3857903f2030c66f8b4916b220e449782e510a61b5c3c1881f0ada35342c487a30dce0de2094c91b13c625dc15e816b0f021774337894d0efe1b5436983d91006237c470882f06361cfc2dc8931122a0e4c0e3401180ee0af417787a903f6239c0a887f10a2604cc00881f3025106660cc8dfb0192209c36587b3057a143c0b586b90e9a1fe410d8271063e10ac4f189771196151a215cdd11ade278c13a86cb0f66246c2eb820d17c233d44bb8391185e11946a28d311b7a1dbc28782a502d6198c62c85e70a8e15e40fc88b701861fc44a68b4916b2115c5e682db06820afc28f842b125e18ec06380db19d21b5c3c1856f0f56167438e855a8333032449986b881931b2c03b88270a1e27842a181490a660324184875a819337ec0648d6f0ede143c0b588270d9627840a482bd098a06643d98533061a15a4366872b16b2155c44c8dd31a62278c4bb8dbd0cc6316448d83af0fe225345f0821b05b61e143368bcd119a158c10688630a62146444d834b0ec633d44bc843d0a521eac5a4892e8193143c0b588270d9627840a482bd098a06643d985330192217a3d9c9e312ee1b2c15e850f054a05ac23f884107b21eca417c91d1125209e4ef876393c6143c152816b0bce1ef40fc475f9be637146ed81b087ab09a43bb83d48eb7112c00846cb93c6277436585e68b671adc3bb41b18b2a06c21bcc9411b8a376c6fa8445064610d42798def0b520de444c45299a8a0f9c2d94085810a0f941d5450f93b2143c29445dd93c625dc23f450f8a1e278c365875a8a1f276448e86af13c21d7c0a482bd13c625dc33788b10eb607ac28784c70bba25644aa8305095d1d7e4ee89e30d96179a3adc9e312ee11fa294c9e312ee247433788b108fe1b5436985dd116e244c34c868c8a1307ac3658508853f0a7c29445b38b4a16ca243c9e1027e121c1dd4753886a0c8a1facbf317ea075c0e681d107e913262308270886f132421b47498ec6223c3a44437858a10da1d9c0c30765188e311810c8a0337ec280467d8eb61d8c4f745c98ea6212a1fcc6190b91045e44c81170ec90fd61fa83f913d916ce1b585b28c4b226c35d46238d8a262213fc2cf0d8a09fa2d9c56d0b65164e6e285928b7f33cc4ef85170b410f5e66f83d68ab7162c6a6836b0ab616ce2d887a309761b9c1918df30a0210d214dcd63053516a62df8df08b2b1d7c2d945938ebe37822c5cd510b51156e6a88d688a7b14f42ca45318a7a164a005c00b0b2512ee713858a888b389c22244359c4e10d2118c869046221aa257c5350c49120629a898285070a0c4f140df81be27621c3c5310ab50cf625d848085930b2419e4263870e276a102c20504c50c7e011867c811f00340474033866600ca11fc23f13b90c2618489e0820f041c18f40a1895e0282281c6230bfd041e0868502818b0314083407980f209a213fc27f11291f9e21e85a68d23337c3f3411d823a11ec08943d799ce0f5c69c453f8d22249a297c1430eed1206297853e823b044c240811c8ab70b242ad480f90f6107c1e646bb99be277c67985171141071e0e386ba8e431c8442547e799ce0f5a3eecde71bd2199c243881c88ef23fc23b433d8a620cf2338c6710d821f9a39fc88510ea21b22bec57d0e7e27ba3a9c1f103ee1f722e9c09507ca1d4a24ac8850ba5094e6228253188507de011802101e907a60f181e9092907c60f881f709291fbe00c801b01e91b464f186d112691f9e40781cc8fc734c41f388488fbb21f428f47c5851a2072391c9d9179619c439147b986ae34e2341cbe90d05071e02a81c708a5) (ReplayFast.packedGroup 6 0x259421081a509e103de18788fb087e19d2075c6bb088902ee4f083491276143a058c03703860c9a04cc13101ae1eea041cdd3007b008400e8dbd1132175a01dc9db016200ec19b899913ae004415180d10ace278425f80bb14f214d420f81970cae03aa01dc0b1133227840fc84bf0176275c0688083054614d432b808904f2107c07b8335094a125c04c847505721994074803d00760b8c17a82f1010a193c1d682710a3a0f7c0a6826106e2159207bc0b10cae26644eb80d10ace065c20f89e1097e02ec00882a314f214d4075c9d70112278423f84dd0c8223541d8813f0e9e15a205dc375016322344eb84931336195c1f38d451a62337c4cc89d7002230640418bcb0e36031c0588b59059e197c298853913b218e462c889b0c3a0d945a48be1119a02246b782a3132a26343de85790ca6199443c887500de1e4c3c5863b07120f2c38f88550c9215b421487a30a0a0e042d4825a816302c40c189da81632664058855d093a154c4ed84a104be042a058c9d7054602c44ed865d0c7102c609389d68133159c19b83350952228a045c85d0b51020e041837513ae107c04480b114f2022c01b85d107320ea42f1408b87761ba4041c99913ae266c05d83bb02ea02c44f08535011602040d2808902f20a8c0ff84170e26020c07480eb04e21084182861b105603dc208408b93ae02ec1dd81790116000409d86ad0d55022e32b899913ae00441dd8cdf1692266c05d888d0c2a2d641a08c19018e14c41f38d311ade05d40588179054635146e98a790a6a276c5f08663106a16c4616865f0c5214e404586390636316414783f9113614f4137861d0e3e06b422383650ab620740a586f50f46141c622838110c2212c28285a9069a0c8415a88d10612091a045c9d7111a185448d82a302f2106c0448d311ba6278404c8d311a8a0f9c4eb801119be0d0460c80c70a622d645f085b10cbe14e415189db106a30b43148663179a233410d861d06ca278425f8b490b8202246b781791ba60c2c22483770c9a171443d84250bf231641478411053e14f416282dd0e3e04746de82030ab6022c1b582a90331026604c8d4507ce004466f83411832031c2988b5917c216c432f85390546276c41a8c2d0c52198c5e688cd043618741b28b490a2e17046b7817910f610942fc8c59051e104414f853d048e0b143b28dbd0e3e33cc1b5855b0b79026633283db0d6e1aac1cc87d90eee09a41d6861b0dfe1e2c04c87d50f8507fe24980e883331e8c28282b503fe06621ddc9d70f7905d64cc89e102ea276a0d2c037006a0e6429f412b8022079426740bb8ace219c53c899913ae0a8c0588089017627844ed8175025501e632a80788257178c20185b311a902ee4eb87bc816326644eb801102620224151812b03ce02c410984dd14f211fa058c9d7026205e415189e1016202ec06b83bb034a00d43d48472825726644f089d7002204c40bc82a30a6a04ac3dd80b10176035c1dd81a5006a11cc52784a5089212843d4856909721f6423c8639078e065a239c47313b50eee248848d0775181618586548bf3186c1e645c58cd211d64f083050fe611d22e0c5530565042e4cc853513ae042c06186ad071d042e08589d68897278425f844b0e6916ee0ee860e8a7b2d6460c863b1062141c129c2530e95149e46685ba824f0dd420f85670c0a0cdc19a812713b5083629e85310a4e30640634119806e04620c6c649031a20f441188ed04190f2e1e589250b9d16f633987a310ba1b9c2d4875e8b4f05c43a641d381a2169a084c7bd0211072e0e981ca8313062439445958f5616f4429450990ea220a280c5090b5111161b285f8802300444ed443599be14121c6c877071a1712170c435088a140213bc85305c109ae160827704d6170431944898c3e1db2170c34310ba115c2ca41558282122209dc88d0fa618e4170412390d2254424c81550245024e049813a8a23278425e85108b5335141f3885a8b4f187c4ab458396b22f2c466872316b221843e285828397072c138453f922209a2279c1f703e218bc39044df93ba0774359433f9ba20cfa190c5b7064111166de8660867f0d346de84650ebd0c862d38445067e10d42798dbd0b510a8641883210c7505b615e84df02da0a8429f400b862e002a2e3c16b0b8d18ee3d386318f2219142b5462f83ee1fbc12e46258602202a311c91d127d0e864ee813d074208fc0f5873a8c1330bc4ee844f0a7917e62b6859586d61e8c2eb403f9b7a11942ca8593007d141628287b88bbb36f423285d78dce165401fc4bb007e1d4a1a1c3e70685171e0c2890713b116ee3d3821a8117276c5f086630b3501ae035842919d2022a2dcc3410c46276a2d8c9db0aae1a0a222cdf5088914066fa850089e737d4279403f9be6140201dc03f007500f601e803a8b4f371c6ed45a599d218c225dcdfb0975162e46c858a887b10f42c543438686169a1abc3571a750f6e4b389d6820b0f6c0824147828e2782193c32713b1160e33c89da8ac722dc2b142cd859a277a047c021011d0f6e13f83da8a47171c378410784fe2f8428383db13b6160c362810685ab148c16a877484c70af4131427f84fe276a2c2c313185905d622581748b0317cc367425f93b6278409f825f077505d60a281e502e9159623d856483f30b140fc456384ce08cc42c452993b6)) (q (ReplayFast.packedGroup 6 0x275c29a89db17c200442628c1901562d6421c857b00a620ac1a980fd1236037c44b86af008d01ce03980b3049901ce6de899b00c618f41f38d451a620d946b7803b19ea277c4cc89d71ba627841b58073082e0ce468486150022337c35c883910a6156c22287a31bce37a43ee808511ee158c2d4894310ba13ac33983150b02028a059cbe10022306418b800b05b20d2c62c865f100e0b6a055c3170b62197c44d8c59100e27645e686630a4d028e01d89df08722d645a4871080e7276c29a899b1332278401d89df061a01cc34380630c7a20ac1f38d311ade33d46a28dd3014602ec4cc89d70022022401d89df13c2131429a899b061a01cc34383e1039a20ac53c88990b32012c387835300c20db43a6891b016602ac5ac80fd0d5e011a05dc44513ae00444f084c5061a337c151883910a634243f780f5067611ac09f850f0afe02e405f87bb036e019c05440b397962f3435285e3093502ae5f08b4902fd028e1f38d4506ca0dac67a87ab0ab611143d18899010a1fbc2d486d910b902666a2843d0ab60d141f384450f4604a404284350b51018e4ed803b133626644f081bf13be13144eb82a301a210bc186853506ea1a1c0398063123a028c29a899b1332278401d89df085e0dd40df89d700220a8c00d8023017602e406b8099065619543dd40998132004415180d1032e09f43dd40998a6a26644cd83750076277c00d8023017602fc21789e1061a1a1c0ae847b027e275c1ac8159013206ea051c06b06561e643578655033e1a3c2aa855f05720f7c1f1839913da012c398409981a20ae4162831d0831018e29a899b1332278401d89df061a10bc1ba81bf098a275c00882a301a227640b580630036008c23580bb0132079c055819704e602ca031c9d902d614d44cd899913c200ec4ef830d085e0dd426280a31332275c01d899b13c2277c186842f06ea1a1c29a8073098a01ac1e8814503ea018c08589d90546054c3288271006e107c3d0410b859a012c1cc40a38a1e0e4c2e5406b86b2013c3bc403b8146275c01d806b13b21ef41518a790fd611fc08584dd0af221ec044884707b6193c2d5891f08a9042e01d806b13b2028c05a859681d703b42bc40df93c204fc26280530a1e02fc0d940039bce37a420e88f71312000c3b940a380d62f2c38d899913ae004460c80c70a62337c4ec803b099a31641f5891f0fd6266c4ed80a3185a2f8415180df083e034404483850a2e0dd41f38d311a8a374c4f08a790bc6126c1d487fd0fee1f5c1f0867f0a7633cc45989890b420d7444d836501d6218435d86731096156c42e88d11a9a0df42c4838105360212079c1dd055903ae150863b0c5216140e640df94f21742064c5911071028e4eb80d105460774156874c810b0d342db84bb05c20c8a035ca790cae26644eb85e30ca601ac01d891d12161a9435189db0f7a1fac042878b00de124c43d87d10f8102164f084c713ae04ac04482a3115e22340ff8493006a1ddc46a806f00e3275c00882a3016e121c081865480d7275c035865309ba1ef432b80710d5a01bc37b81010d5501c64cc89d70a6a266c4ed806b010a194c26e87bd00e204c404482a304e200dc35680e880e3275c00881e503ce022415189e1123602c403884c70baa09c4193813f0e9e00d4302856880e3004404482a304260f94192807107aa00d435680f2810b194c1f0899913c20c144eb80890102275c03587bd011207941518777006a22340ff406b9332266c6a2803b13b62f3438d89d70022306406385310cc60a8c6e989e11b7a195c5f082db1a62197c1f3808900d60074010830507c2226466f86b90a7202144b287bd01020dd43bb8d6f06ba00d43d3821b03fe18743f280ea810b29e423f406b93ae01ac3de40819332278432086350d0d01ae4cc89d7002230645e6871b018e00ec4cd853514f2276c6a282db0cbe195c6988be11b7a14c433182a31ba627840408b59119a1e9c10d834b00d6006c00f87b1027e02640b388990a1e337c35d8c2d19e616fc28b88390b16156c4308345105204942eb406b9332275c0088c19179a1c6c063803b133614d453c89db1a8a0b6c32f85310cc62f844f0865701022d6446687a704360d2c446808907ce34c46de816b0546374c089891b00d602140088c19179a1c6c06382db0cbe14c43318be1119a1e9c10d834b07ce05ac1518d450c362d2462c86fd052e229c38888d719be05940b082b90b3a141438f83650b460df41a285d71bce37a4274876509061ac41c78111022d0216407811d050a1c1418983e5185a2184414859d010a11fc31c83750c81021662c86fd052e212c0b281610572169410b885301920f9404483750812021432080a30f161dc43dd40c99ade1114291826a80d7044c0088c19179a1c6c06382db0cbe14c43318be1119a1e9c10d834b01120f9c6988dbd02d60a8c6a280df00320a143828313185a2184414859d06ca032430d8b4918b21bf414b84ff00d6337c0b282b90b4a141425588c71a9a168c1be8589068a175c3738de71bd213a433385b706f2120c358838b1ade042c1ed88650a4103261f28285111a0224151880f0e2a1904042878b0192173a092c1fb06f904764eb880f01120a8c33282708217004404482a301e601d426e847e8103246c1618081024a05ac151890b098e11fc3a084f709f2) (ReplayFast.packedGroup 6 0x23f4073407189460682006c00d002a0d1a033c2a30856190a031c0390ff5011e1d48665011a1c1a01ec85d09e610d200bc9e300062412007c00f13b2018c00789d913ae019c01e85350022276462c89e303ca259401d89dd129204ac28d85c1025e0a9400b801302e6029c4ed816d01620af4023849f091e211412181a10602236c1ac406793c6275c4ec81e5025e0a9434a406393ae07944f18c5912d2259439e847e807b31644f189d703ca259401d89dd025e005c00981730336276a01dc03b13c5003e4ed8c5913c6003c36d80030a91003e62c806700e2316403389d713ba00f462c89e3011224940f282bd0f2e05f415182990aba154c37284c30286003c00985e5049e081430d806310d2223c44280730dc6152429a828b08fe262c4b88965102e06ec4aa813308ba0c04158880b08020f6a039c28103ca277415e817d05460a642a9855d02861794102803d098609bc2f984a7062101c64ef803d13ad019e34b890680cb278c371854880c720842814053859e18a44148b490a3d00f64ee82a3007a187c30d85bb13b500f601e8786809f187c30d8292807b277437289da8077000c2a6403193c61b6c0018548805f00441518089000600bc05b84dd0a8d00be0f580030a91009600889d6800f1b6c2a48003804a018c003899913c200ec00189db0c36277c26289d701120c3453c85350bc600bc4348659005204ac4ec402f93ae004415189e10e9e04fc287402580c6001c4cc89e10076000c4ed861b13be13144eb8089005e0c3429a844b004a00a4434402f9332275c4f08007005e018c001803b13be0c344ca898d14f21e3c3ae804f0c36125448d827b0546196434b85e103160bec3a3823b046a276c2e7803100a21dfc01c80350d920ac422f8440800f26644eb803d019a001c03182a3000627844cd803b13be0c344ca8a790112219c0278559123e1fa43f585e30d5a276c32783db00a21e2c3e187690d922064408861510b20c6c4a1857509d60c52027c0cd13b200d40c089da807b26640318657000e3164001899b007626544c68a7908fe178c4eb8dbd07ce34c400882a3183235bc67a89df1a8a374c4f0891b0d721ab44ed8be1099601bc400831716921e2c5ac85b90156036c126803d1b7a0f9c6a2836506d62d244eb806f12e200440448dd3031a01c428381050f56156c22287a30cce02141f985a910ba337c339403d9bd225fc22280410f5607740f28655185a1ddc08182eb0c521bdc0e6853c800f276c29a803b133227844ef830d00c6000c25e844b000e1284406802913ae004404485110aa6011c1518a79123611fc2f1886910e2124c30f80ed00de19943c5815104e20444087832508fa25fa003c0630cae26644eb80891336278401d80030a6a277c186844b030612f41518995131a29e4003804b00a21ddc012802907321aa4040834708920c242898511035e1e2c14888370c3e23c424a8561090a19f2003c9e110022d642ab89d700223064063853118b2337c1f5818313be12f46988dbd07ce0a8c3798c2d0a6a011c6b7830d19ea35146e982f707fa1b242168b4900a60004224830905d620340a5811304fe197c314889b000e185418d84470d1621a2003c24d107227645e68365047a0acc172851f06d6156c01e884b009e1e8c21a8007053a1b9c2d4861f0cc21254242857d0361014e4ef89e105ee10b418683fd10022d642ab89d700223064063853118b2337c1f58183097a246c6988dbd01120f9c15186f3185a011c2258cf51a8a374c25c87cb053e1954123803317960b3c32f889b049a0d941b5804f030e05ec28e8427054e193c248878b0fda0bc440685110b9e0bcc40d837302a900964eb82a313c2203401281e70f51013e60c82cf0c52155c063865f113620e411e855b0f461b9c01e8765106206c433986610b5214142e4885c808f10dc0b1846c807b18dc1b082588053105c40586c90d36013c3bb82388007276c0018652804b275c00889e1027e143c05c80d70439000e4cc89d7002202244cd803b13be000c199853513c20c3422587770a8a137404083e1004a0cb41998407076a187c0c8402585460224415806500ce02dc3568668800726644f0899b0076277c1868cf513ae29e429a80470bce022460c89db17c2337c151800316b2240c21c882b01f603e40764003815602cc41c824d007a27642d382db1332275c53c80470bce0a8c031874d19be00ec4ef89e113b613145f08c19133611fc04484dd06f60ddc6b7830d19ea14d4039812b04d200a4012862d03fe105c4158237185a18a40018c590e82100435b40038c7a2f3438d83e71a8a34c41b28dd3047a156c3d18381010a020c2d48dbd088a199c00182ee807b266c031863d07ce351469883651332275c53c80470bce0a8c3a6803b13be27844ed84c517c2306423f83771ade0c3467a8dd30a6a196415b8c590b7201cc0798c2d0c5208f4051855b0872024c02982c30f460d4c16883f1070200f422d40a394f2011c2f38c1917c22d242dc86290a6a26644cd803b13be018c31e837708fe276c4eb82a300e61ae448d8971011213746988d6f1ba626544c68b5912061ab4037878b0b9e03b40748665046a009416a883d0caa141c03a88311b7a0262039c9d713c2033425c8655028a010405281fc808f275c039899913c2266c01d89df061a))) (q (q (ReplayFast.packedGroup 6 0x258c421835b027a059c0ad85ac811f277c26180250876037410284db0b1d01fe10e84d1025e0e644b1826901c60eb2034c04500aa27744eb82af02de1e244ba807f00d200640e1845913be087c047406993ae01544ee804500d20abc0448953018101a625b885f00d1023e454804c80ff0c7c034c45913bd018e4ee809d058e0094157808908d202f413881310742137410940558db6000c2a4404d855e05bc269819c808b01144ee8702808b01140f589d7117e15244f085350292015402281eb117e278425f89e30a92077c0f089d70112013420f80cf09b60dfc3d4822b01c6178c1d2405593be189c18484da809b278c2e6838d0dc21cb2022c05513c2052425f8025089a01344eb82af1236011448789e301121344031404580aa27840a484bf004a11340268045110e275c157816f00d2022420f84d5019e0dfc23885d504e21bac229861b023203fa034c1091159018e157841f019e1ba4332837f00c609c435e80eb015901560228733063225ca026c9d7004a0abc00c801f004215dc26e807f13ae01a419b85df00aa013430d8149004a006401082af003e15dc26e824f008a09142c382c1048205da03fc9e10bd901a64eb802500320084157801f0aee1374376812f008a278c034802513ae0abc00c8021003e15dc26e808e80d309a41cf8001031101164eb8025055e01fc0228019003e00842bb84dd011e277c4f08149089a275c31382690b0e0c22022c9d700fe278422680f113ae01fc4f089df0c4e278c0a484c3065e022406587a9023a243c0928133004a275c03f89e113be189c4f180890292130c1578817043a011406f89e113be0c0c19787a9015a1d542b4823f11a604d40ab806906b623e41ff83aa824b10141ff891b01d60f242c386bc823b27844ef830300460d6c0358139026a02b426e897507061d42078c11d0112275c01b82af01e2102c1ff80e881e3277c02589d7006e130c19782af06aa251c02f861301e1047601289d704e20224174408f8a5a161c04740cb93c2277c18181490a661882022c9e113be0c0c19782230442011409a87a906b6101426c407f823a275c01282af0112134409280cb06ce0e0c03f412593ae00944ef862701121cbc157832f04d20d9c20f837f0f5e0e94025876101c60fda08ec4dd0bd9045e00c801f004215da084c9d70c360a8c2b3808d0211043e19f89e080e301c44ec410d83ba1574164841700cd042e0c1818502d6241c4ec40b181622762038c1c100e104164eb802f067900fe042803f1ba5002600489da81fb1adc13440fb850e1ac2075c641029e1502046c08d13c5028e4f1844d12ca07ca046c1eb03ba03ac2a4400b8a3608640af83a88013002c4f0866313b2023429d8009123a2fd44b4869f05cd0236004866313b2002c4f086bf011a252c4ef8301123a0a341e98bf5120e1fac350869f12620e6407d86ef014503ee43a88790bea1e4c3f880f992da278a051c32906c61f02046c15107a6198c4ec86c1028224744eb8bf5011a1a7c27388b109ba022432786ac811b00244b4400b80121d3407c8d310012198c4ec891f19be278c05186710e1e0a3407a83d307de02345f0802518320c5c0058bf50d2e1a4c34f8c5907d603ec4f1866313b2275c23b80d7000607ac2a440fb96b215e42d8887510f22d2432f8dbd021a226c20e86b90b3a17dc38f80bb1ba6209449888b112da1e4a05dcd6f04ee11143398d45017633d207cc08d1009028e33189d9004214ec0048bf5123a1d343c286a10d3e089c457408d93c6275c06880250546198c4ec80f90112107c07d80f313ba000c0da80a30a9213742af8555081a07ac04683a881f70024331855913b103e6004866313b224744eb80d10546242c079889113b903ae00189dc81bf278c2a385ed04560c0c4f0408d811a0fd206bc697056e02ca05fc6e513ba03442b380a28177173440940b993be0c041af880a81670a8c1d9400993ae00240c182a3017602cc4ef8279017102ee4ee86f30b3e180205cc66313b22fd45f980b90c3e278c329886910d608c4447826512da117205cc0090147278c00180a2816700243de89e30006028e2a480171029002600480a2815f278c2a3847f03d6029a051c9df014628f44eb802501120a8c05189df0aba154c5fa8bf303a2075c14683d3085a0e644f6876b0a3627744f180030aba154c0eb8bf517e607444ef80a3085a27b415580250546105c2b3849d0942198c4ec83d310d215e430f88750e4e21e42a480eb08ba0ef40f580750e9202ba051c9df0146159c4f1866313b20b7c186830113c2073429d87ad11c6029c2a485470ae215cc4b8896d041624c43bd87930d1608c2053c53500060e42051c00913be12742538bf306a20d6c02881ab0352159c00489df0aba154c0c180a30ace15e44eb82a310ea21e44f1800913be15742a9866313b20f4c5fa8bf300021954121804f0ca621a4447896d08b9028e2bc89d7054621d443c866313b22fd45f981d103ae0f4c05189e3055625b44f6847f0a8e194c1af81eb08dd028e3c9888f10d218541ec882f04ce1522049c9df08721392004c9d70ace278c2bc87bd17e62fd433189d90d860a8c43c8875111a18e42dd89dd0006194c4b687930cfa0022041c4210c9d02060128c1916b216c4314853d0ad6198c2c1403d983200f2039c425122e) (ReplayFast.packedGroup 6 0x232c31f40298896150c25284a10052019a023c017067a00ac023800b0022005c4ee89df0112130c138804b00921e2c0268333094e0cb425484db08a6072c0e4805510f621b420b82c9054603ea02ac05900ba022415180e6809b003c4ec891f0016277c3b4861100be016c3e3887b01dd012600589df0056011c138804b001e276400b89dd043e0224261864f10f61094213886d1206105c3a883e30092130c25384a90592256a024c76906d2018415d81830729011e00b89dd0016003c4ec89df043e02242618047066612941968083001e276448f86970016277c18085fb12260f843c580490a6a22dc28c897f0eae0dec2f540498016277c00789d902721e2c48f8697060217ec48980650a9201f4435875706f61c542f5870b12fe17fc45c860c808f21a421088eb0c9d00ae015801713b900ae044824f015e13740ee80fe8037014402584c904d1003e4ed89d70b6a002c4348421082e003c00d8025055e07ac1db89dd049e029c17e401b803600942f18285004200644eb8089055e277c02485db03be07842a486c7123614d438b85d3077202541f2864f06ee1ddc088811f0f160bc40b48051022a2784229897f05e600ac0e285e905c60d5440d836e8037005c4ee400f90d2105c2da89d70842276c0448d31055e337c6b7800b13be1c5c02381eb013e0edc06589dd0d8e246c02a891b13be1b1c1db89dd004a0abc04480cb013e01f40f58417001e17bc186882b0136006c18680a30a8a00a200dc6b90982233c306400f9a8a0f9c07a8cf513ba113c0268c19185e2f842dc862911d220e4429856d0f4636f41a080c70a6214e44bc836506d6277c00d810f124616a41cc827110ba0c04339884310620ddc1bd800f01f901564f085430bde0c340a4882b0ad2026c091814701520b2c228877f0d9a0ebc4bf8040808f0f9c6a28341004a30640638531011234c41578cf513be178c327878b002e277402685db0a7236f40998131025e25e42a486c7123622bc07a85f1008e277c1868149095e253c0e1804b0b4e114a023c01b124609c427181cf00a21dda022c4dd01b20394134401b93c211946e889dd089e30bc60c8807088a010c16d88530a9e0322005c017008e2764022800b00aa006c2da89d713b6022415789dd08ee02744f086f903aa1a7428581250a2a24642958433006a018c3bb812c80ab276c26b801708ee2782005c04713b2275c02a891b13b6242c31c800a80ab011c4ec801b0c71011e023850d13ae17844ed806900e2015443487db0be501c64eb850d13b601a428485e1126e24b434b80bf10f201c43a389ef0eb21d0a05fc9d70a1a276c03483cc80e303e423f40478d2e0fe2022c045076e277404f82ff13ae18ac16586e513b50116443887305fe275c27089e1008a1c0c36889dd08fe137404489db008e276c43d801b0bb6033c3a6812f06fe002c3ab80c4808f276405f850c808b275c38186d113ba01144ec850d00e2276a022c089008a278a009c04707490036009800c8247048c4ef4029911a00a2093c69513c5049634089e2823b000c0da4079897201e208dc00308dd046600184f4822b17f44eb40eb811203ac4f1410981a21222033c1dd00cd041615189d68207000c0da400f801e277a017c9d7005e278a07fc0110b1903de00887fe81e300444a440e3841a182206dc65f01b6192a06fcbe1004a13b2021cbe1004a306418b40118022275a005c9e301be1a74157891b002e002c26b86b913c2132c0a4804303d6186c1f487370be6089416f87db0fbe081c38083910ad21d143fa40df802e2772003c00713c5029e05389e281bb04144f140038006278a037c06f13c503664b289e28197254c4f140418082278a060c64113c502f634289e2815b0f3c4f140a18dbe278a04fc6e313c502464b889e280fb1b844f1404d8682153c06380251831010e2658171004a0abc2e8847f09ba022420f85db008a04bc1ba807d0f3a03ac13885d508a6010c134804d023501b603682110466095436688b701ed023e4ec85d5064d01fe4eb85c70165001e0448007008a2772023c0b7008d01ce00889d680e3275c30d888910d201a603486e513b901a60348183052a0232034c9e300061b6c2a4405587d2278a01ec6730079006e00d89d702f2278c22189dd0006159c06887090a91013626e85410206182a022c2af0262254c2f185da8037276c4f1800b86ea275c044841f00d2002c28d809e8017275c00580370386007400c805513ba033c03e839f00fe0abc04480a1070e006c039879f0099002e03f8069008a0dd402a89dd004a033c4eb807d073e0abc04480a1083e023c268800b07320eb43c580ad0dc21b8c277807113ae107c0128089055e13441cc83ad0862137403e8133025e02441344071909e01c409b81bc80e30e1c4eb8025055e05bc10e824b0c2e01c2056c06906ea275c20f802500aa2774044808f0862178a04fc3e3075101ce0e182af095a128c15d82510229006e00e801b00e5023e1ba805513ae01fc44680690112028420f81eb011e27740128a2d055e02240b785d907c60f7c1cc8131027a084c26e80ad096a242415d82d70742027c06c40ad82de0af444f408f8752178a03fc069008a0dd402a89dd004a033c4eb807d055e0224050841f070e00b40b789df098610bc18f808f009611a403f84db060e)) (q (ReplayFast.packedGroup 6 0x137400589df0002276448e8d3110ba1fbc0f481f110aa175c6e9866b03da03741f9401d98321c6c4038c590012226c4c4865e802f276c007801709ba00044ec89d70b520a8c084865313ba03cc2ac401788ae1e8c01f400f89ba35bc3a6800f056e04142f1865303d621344ee40158212275c15189dd01e61562007c61b000d002e00089d9123a242c00089d90d32247400589dd13ae0a8c08181190fd61ef4356806f0f1616ac3e685ce8017275c151890b01e61ef2002c9d701121ab4009400193ae000401b80050732002a002c00f13ae001420f808901821d344ed801f0cee07ca002c01507ce35140008cdf002230640048d311ade1d345f0804301be007c62c83eb003a06546de8bcd05b6197c44d861d06ca0dac0118001003a065416d8bcd002a275c01b8131073204cc3a6801f13b6169c6b7801118320024044800f000a005c18383990072008417684610756137443d87f10a421b343088328802f09740138dbd07ce351469880df13ae337c62c83eb0086197c44d861d06ca0dac5f089db0d72246c01c8089001e21ec07087bf06620e743c58cf5185a0d7429483a7107218ec42584dd0b2a14143f8855b0b5220943d18084800b037c4eb800119be1d3400f8c5907d6010c0088c19003a065416d865f113618745e68015006e04c41cc8dbd031e064c0978be113b6169c6b783e71a8a00e400480170112003c6988655097201e41a380b3073a1a3c44c827116b227740b282b9119a001431d887b084a109c38f86ef0b5e111406a8dd08047277c67986bb0a2e0d742ad863b0f4619cc045803e803b1d3400f89db0d72132c2d3801507ce35144eb8001006e00e41578089001e00bc26e8dbd005a037401186ad0ca604dc4ee801d073a187c4a8402d93be135c6e9802c805f275c00887c9011900b606f8cdf0e9a007c62c83eb00862f846b780111832002469889df19e6145c1a0802f1236226442a802d0ffa1542017c5a1131214bc222402393ae03743568026802b005426e89d7021200441578089001e02343568012802b008c4eb8109055e11fc0f58015052e276c3298718804705ac4ed40158e7a118a002c0c10ca50006046800f002e000409789d7000a04c415780890d5a119c4eb85a713b61ab400a86b90996004408487bd01a6187c4ef830712a2039c00e89dd0006194c17e80450182025c035401f8e82001a00ec45112c100164eb82af011212e44eb86ad01d100063a6891b0022005c4eb82af00021954020801d0022275c00b80010caa1f2428e82af0082276c2d3874d0d72246c3c588ab04121a8c16980b10346071425884b305f20fec010800500da049a00ec01d03b607640d3877f02061a3423f82110d461cf427e848b061d00063a686b913ae000400f801d05da008c07b89dd005e1374329402f80221f24046401d8022275c01886b90e9a169c00f800f13ae0abc4ed802d0046007401789dd006a14d42f1873d040219dc1ce88690212105c136403589ba151a018c7c9011900be26e8652805b00444eb808901ee277401684dd0ca500b603d82128057000c2cb80a10a91008e4ed8271011e201c2cb86990232277433b87f9016a277a00fc9db0e9a007c01180f1011e277434c8003015a152200bc9d7019e033400b886b10f6045200bc9d7019a00d4157808914ce07fa007c9d7001e1ab408a802b13ba005c0f589d70ca603643bb402b8056186c003402b801e00ac1ce89da805705c43a64017801e005c4ee801113ae178c2ed812f0eee275c3568114802f000c2a4400f801e277c3cb8cf51236103c4eb8d310012004406880cd018630645ac86b90c3e242c3b68557011a276c5f080431a8a26245a480ab07ce1ddc06d8dbd01b2194c2a380af13ba30bc3fc808111321eac2228dd11196374a007c7bd13ad002e078802f13b9001e01680310056005c007800b13be275c4f080250cb21d344ec86b90ff2001c1ee8270805b003c018802d0016277c00b89e10062276c0a4891b13ae0224007878f008e054c09c8363026a06e4240841f0745011e4ef89e10606275c1ad849907fe101442880eb0a6e1af2018c9dd006100ae00789d7001609e44ef402993be012c3b0843a802f003c00589df13ae09e401489d7001e002c4ef89450e9a1ae44ec89db004a005c4ee80890ff2107c003831f06ea009a014c9d7001e002c4ef807309c2104c00b81eb09ba277401482af13b6189c3b3808901b20dfc20f843100261d84025840b082a1b1c1aa4029802e27744eb800f13b2188c37289da804f0e6413880c1015d003e4ed8027001e276434b874c804f275c02385e30016277c00789d9043e35bc015876d1a622f2c00b8011067a03d4014800f0022002c0158bcb002e0cf44ee844f185e3064013814317c21c6c67a89df001201dc4c485450c522574138830119be024c3398b59119a1b72013c01713ba002c4ef8049094e12a415180270c01012602384dd009214d431f4049801e276400580470056005c34b89810a3a0122014c85d0b5200a45f08d451b7a27742278c190e36031c2a78c2f07ce14c467a8009131218a44748cdf0696093441c836510a60dac2ad87a3021d01260f589dd13be130c39c8183057a043411f895912de255412186250c0d00a6005801713be0cf44ee84c30bde0c34014800f13b2011c34b898109ba) (q (ReplayFast.packedGroup 6 0x1bc2a3400593ae00b45ac8b4904fe00d46b78dbd005e003c616855701c6004460c801d000e316444d834b001621a4446824d000a0dac4ee80030a92028421089db13be33d43b6855b0f4634c420b80890546002409589d91796337c28f82bf002a16a4087830d129e009446288bd0be620ba007cb4913ae00d40038c5900223064616802d16b2007444d800f19ea004c3d588051a61004e4eb89db000e31640168c2d17c20202007c03500162234434400b93ae00d40038c59005a2d640088c19054627740018c2d0c3e299c30c8b49003a226c01c8549006e04743d280f9012202b40278d31058215e466f85f30efe21d400580130d761c7c3f087cf0a96173c4928921179a20f4007401393ae00dc01a802d0c322774003861f054600e40018549015a002c0ea8dd31ade36f408e87a51a620f9c62c8011183230b45ac8b49003a226c2ab80e30696337c30e803b1a8a0d941b580890af203b426e8a6703fe015c2f9877f00ea226402782c1008204cc04880f90ada1e8c48d80bd0dce22bc2e7818d05aa06c43e781070055003e39280528017275c01a8d6f1b7a276c003861f054600e40cf802d0c32277408e87a51a620f9c62c8011183230b45ac8b49003a226c2ab80e30696337c30e803b1a8a0d941b580890af203b426e8a6703fe015c01180370d5a01bc09c81510006152405685f305be004c2a9855d009e0ae407f85250082277c67a800f0d8e15b43d1800b13ae276c003861f054600e40cf84a7006d002e3f6835900a206bc1de877717c207bc052808100322024339881f0016043a01dc9d713b600d430f82a3007218644ee811d011215e4076801109ba1e9453381ff00ae008c01b86ad00de04e4009837b0006152405685f305be1ccc2e683c5077e277c225854506b100e64ee800303d6152201bc9dd003f195c000400f93ae004460c8c2d005a2d6400e8cf513be007c44d827f10721e34387800e803f33d40088c19005a2d642ab80c7185a18a427d801e806b277401a8657000100d64eb806913b500c64ee800309ba151a016c02d0cae2772017c90113b900b64eb802d000200bc00381eb145202cc4ed402f93ba000c2a4402d93ae0004003842313b500ae418802b0cc100962c98dd3038e198401282b480570f5c2d4402583c606c2011c0b704e9008609089de80170d5c005401f8df608f200ec557018e197c459825304fd00666168c190b062d644258253069d005660c863b0079003e1448852800f186c003400b9a9a1402002cd3107ce1f9a000c9d70112003c00e864f13ae0224005800f020a00044ec8017002a1fac265891d1216277c0028101003203cc25c80a50b8500661ba800113b2247448589db13ae201c012800b000a023406b8b491b7a0e5c6ac8d3118b2010c60c8be117961c6c004898901b633d432f889b16b223343d386310f561f9c6b7836b002a374c616801f185a008400089d9123a242c4ed89d7100e0094044800b020a023406b8d6f19ea31640218c1917c22f2c38d80091312197c44d8d3116b223343d386310f5636f400e80151ba6036c00c866502120262010c9db13ae0094044800b001e041400089d9100e005c002891d1216023406b857910ea1fac3c5897f046604cc455809104ae277433e80030d2633d462c804318322f845e5871b0012262432f889b16b223343d386310ade34c43d580b7072e35646de801d002a374c06d89df0212180c1c7820f19be01d41f988990175007e2ad80990f461e34042859b086a16a200bc025042a0232002c01d1b7a0094082800f13ae005c084808d0009005e4eb89db004a022400783a9002a374c4f0800113b2201c62c804318322f845e5871b0012262432f889b0016036c3f584cb123a242c15b810519ea277c69880dd061a021c1cc808d0096035c5ac88cd0f4e18c43d58017185a02646b78761059900764eb86ac802f098c4ed4015800227644038c590086009460c8be117961c6c00489890cbe226c00580db123a242c08287eb001e33d44eb80891a62005c00a800113b2247401281050fd6003c4eb8089003a1dfc04685f3117225fc10a401d8056276200ac9dd185e113c07981dd0c5220c40688109042a1eac6b78d450d5a156c21e87a3002a0e9200bc00113b224744858699004a04143f5800f13ae02240468215002e002c67a800113b2201c62c804313b6009460c8be117961c6c00489890cbe226c48e890b13ae023406b8b59119a1e9c318856f1a621eac3568089001e041405b821501b61fac07981170212103c07a8d450ab6162c32787a30029005e4ee82830be61dfc45c897e802b0e04099878b115e20942ee400f800227645e5800b19be33d40078673004a30645f0871b100e3164004898906ba18ea007c00113b22f2c5f0804313b6009426e801d0016003c6de8cf501be34c400a88390956005c67a8839068609341a582d90a9e00ec62c401786d6005c42e88070e3607dc0f8853b131200943178c1918b220c431d8629119a30b45ac81dd00fd005600089db0016003c0128dbd19ea30640218be117961c6c69880150002276434b8558802b316400a800906d6262432f80db113620e438f8342802b00044ed800f09ba009460c804317c22f2c38d89d913ae34c462c80091312197c44d871f002e007c3d1855b0ca6005200fc9db1b7a) (ReplayFast.packedGroup 4 0x4eb8005000e0a8c4ed80010b76002c00289d7000e00044ed82a30b76000c004400b93be074a001c9d7000a001c000888d082e276c15185bb09861bcc2ae8553057a060c00184a1094e0fb400582eb01720e6c25c814309bd002e00289d7057a00440ee82a308d2046c17e4001800a275c000800713b60af40ee82a302161c34402400993ae187c06888688007002400289d7000607741518011045e0bf2004c00513ae001c00f80090c3e0344434888d13be276c15e86ad00220a8c3798553001603343bb81430306130c4ac800d000a077418083c307820922006c10d0cf6000c0ee8857045a0bf2005c65313ae00144ed8183057a0a8c00881dd050e022426e80eb0182045c07f83df049608a4484882c801300144eb8007003e0a8c2dd89da800b00dc4eb800b13ba000c21080090062275c006803500220224151808d016e276c0058869111a005c3c5857913be130c20b84a7123623ac4bf8113000a003c1bb8777097200cc01180ec801f275c1518011011a02dc005842113b600a4013400d93ae276c01a800b10d2223400880890546005c099808d016e1e2c01780070af221e421089df111e105c0c1800d033e033448d897f04ae063400287cb0eee0084043801a8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240804240000004000900000000004001000a010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240804240000004000900000000004001000a010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240804240000004000900000000004001000a010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 85, 87, 100, 114, 156, 159, 174, 202, 205, 210, 219, 226, 229, 235, 250] 0x40008240804240000004000900000000004001000a010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j17.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
