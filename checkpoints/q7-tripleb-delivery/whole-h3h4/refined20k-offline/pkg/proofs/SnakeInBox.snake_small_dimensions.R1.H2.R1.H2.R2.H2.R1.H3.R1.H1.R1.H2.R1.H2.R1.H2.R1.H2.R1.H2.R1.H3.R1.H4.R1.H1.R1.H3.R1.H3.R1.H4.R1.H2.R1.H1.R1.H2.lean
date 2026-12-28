import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1857032aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23646a899)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc558a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe619c32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x115195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xde1b43584b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea35462855)) (.fork (leaf 0x19626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x10d1d3)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4568ab) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x11518d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x109159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1dd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de37c678c7)) (.fork (leaf 0xea1942a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1141f7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x121812))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3646a895)) (.fork (leaf 0x19226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1b432845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452835) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e638c59873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x10f1bd)) (.fork (leaf 0xee1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619431843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b634c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1171a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x118a2f)) (.fork (leaf 0xd219c32829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba354698c5)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1121df)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45282d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1101c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1121a1) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc49833) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a625c49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3646b897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544a855)) (.fork (leaf 0x15623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca19422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15687c)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc5388f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d89b)) (.fork (leaf 0xce19431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0x120890))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1131a7) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b2354698c5)) (.fork (leaf 0x18624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1141d9)) (.fork (leaf 0x13625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17626c4581b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x114a27)) (.fork (leaf 0x1822844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x15a29416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f85d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1101e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17a2b45288d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c629c51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1111a5) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1161bd)) (.fork (leaf 0xee1bc34867) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1101f7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2344580d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd219422825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644a889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6789f)) (.fork (leaf 0x110197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1b435865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235c4b857)) (.fork (leaf 0x11218d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x111195) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a855)) (.fork (leaf 0x15623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c64859)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x185703604)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23646a859)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x2023c470881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1aa3144a855)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x1161b1) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1101a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x14624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae34c63857)) (.fork (leaf 0x13e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1111d9)) (.fork (leaf 0x1a625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c23827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1121dd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1161f7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x121892))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19416825)) (.fork (leaf 0x1762d459833) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1be2844f89b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12222408809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22e44c889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xee19c2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xba15426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1141bd)) (.fork (leaf 0xd219c31847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10d1f7)) (.fork (leaf 0x1762b45582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a25449815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15229c52889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21a433865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba35469855)) (.fork (leaf 0x15224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66891)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110a1f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1111c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043c841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7506a)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10d197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xced96242))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3646b857)) (.fork (leaf 0x10f18d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba35462855)) (.fork (leaf 0x19623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e234466851)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1bd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ae35469853)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238460881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d432835) (leaf 0x128820))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1161a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235469855)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x16625c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b4558a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x1181ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xea1941a825)) (.fork (leaf 0x1e62d459893) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439865) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233464851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b45282d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d42a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10c151) (leaf 0x112a23)) (.fork (leaf 0x1762bc5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a31461845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1151c7)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d452895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61dc39833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2102202402803004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x115197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x122814))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c48821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c69857)) (.fork (leaf 0x11318d) (leaf 0x131832))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59833) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a632c61883)) (.fork (leaf 0x104169) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544a855)) (.fork (leaf 0x15626c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d045d443258fc61f84108413b827604dc40b43238e32084218ecb93102e313440743158f2a310c3cb431392ce25a45d44311972a256c62b8958861f23645938a968617126c5fd849c86131d843b6826286072afc5cc43018fba2e7217fc907119624ba17ecb9504420b9c470896085f72e4409484f903610b6618882d885f313e427d879485ef2e4c5a1880c85eb04a424a42f3965a2c3a178c27300ee03620dac1b517210bbe41982e792d6259411042e58ba625ac49942e1888214c216fc45105bb159c29342db93ea27e411042d98616083a16bc5670ad2204a16acb930ad6023411942d38ad6149a168c981130a0842020c41300810b3e4af8b94859b4054812424f849e39f2165c24f1cf50b261278e78858f093c73b42418482364a162c2411b210b061208d8e857f09046c642bd8482362a096c12d1b090aee0968d82857304b46c042b7825a35fa15ac12d1af9092e1258d668567092c6b242b18496358a157c24b1ac10ab61258d5e8557002c6ab42a984ca3422153c2651a0d0a961328d048547099468142a1813a339a12dc25b19ad0a7e12d8cd484c30984664426d84c2331a126ccb904da0934655429d84da329a14dcb8f0e410a2e5c5870885132e2c31b428797161762097cb8d025d010631986310081098e5c8879f18561e72020c04101a9095e1b3820e84a71b6c36e8ba8849f39c40008e72836306c45c8408f8cae023c5c9424b9ab608a46ae412d9af235ec095c12b0e3604b45c9412b82562e42123cd6917aa35aa120cd87045a362211fcd491a8e2f3c691400b801634dc6a2400b850e091c1328d0b04a233f41318ced04b6337412b82410496093c129823f0016408c8108c6c8017002c63d423f847e3222129c2531925093e1278ca08497092c65842418482330212bc257199d091e1328251013a096c1308d1f1a42343c6848cf919f633c46748cd719920a241268247195232ac6528c99013e325a144ccb90d7232d2143c26504a202746998d351a4609ec68d8d0919f6339c66f8bc519c109ee6918d0d179a343a136c26d192a089464b426d848e3262132ccff04563402128c09d04c633aa04ec26504da09441268247197632f465a8ca91956329464c809d192d09b61308cca84cb096c66c426384c6098412b8ccc84c7096c66d42619986000c662425b99a2089c66942578482094465f424184960904657424b849e092c64f424f84a6093c648425384a6095c810901f18d5095e0058c7884a708fc64342518482093465642418496090464e424b849e092c647424f849e094480f901d18d109460058c76849f08fc642424d8482091c64d424184960904646424b8496093480e901b18cd09360058c74849708fc64142478482322c123824b2032405c631424b801631c2123c23f18fd09061208247203640646324247801631ca120cc81047f2e3463e400b971231ba004c0091842002a11ec009183e002a11ac009183a002a118c0091836002a117c0091822002a003c00917e2002a002c0051772001a116c005176e001a115c005176a001a001c0051766001a000c0011762000a114c001175e000a113c001175a000a112c0011756000a110cb8f17162e9210fcb8d17122e8a108cb8b171e2e82107cb89171a2e7a106c00b170e0022103c00b170a0022101c00b16f60022100cb71001507fe5b7800a83972d6c00541c996b2002a0decadd001506ee56d800a83672b6400541af94e2002a0d5ca6f001506a6536800a834f240c00341a59202001a0cfc8ff000d062647b8006830b23d4003418391e6001a0bfc8f1000d05f645e800282ef22bc00541759156002a0b9c73d000d05c639d800682df1ce400341678e6e001a0b1c735000d05363998006828f1cc400341458e5e001a0a1c72d000d05063958006827f1bd4001413d8de2000a09dc6ef000504e63768002826f1bac00141358ce6001a099c671000d04863378006823b19b400341158cd6001a086c669000d0406333800681ff199400340fd8cc6001a07dc661000d03e630d800281ef186400140f58c22000a079c60f000503c6305800681cf182400340e18c0e001a068c605000d033630180068197180400340c38bfe001a05ec5fd000d02ee2fd8006814b17e400340a38b86000a050c5b90005027e2db8002813b16d4001409b800e16cc0024099800e16c40024097800e16bc0024095800e16b40024093800e16ac0024091800e16a4002408b8006169c00040878006169400040838006168c000408180061684000407f8006167c000407b8006167400040798b260022037c58f001101b62c1800880d7160400440698afe0022033c57b00110196287800880c7142c00440618872002202fc43500110176180800480b70bec002405985ea001202bc2ab00110156154800880a70a9c004405182860012027c1410009013609d8004809304e4002404782660012022c0ff0001010e07c8000807703d400040398142001201ac09b000900c604c8004805f025c002402d812a0012015c093000900a60308004804f0174002402580b60012011c057000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3cbc1e284268aa32e5c59384648a9f089c311861c87fb2e5c4ff83fc80e3089c03b80708a970d0450b84028a9308a4222810b02050d2e5b3834a8a8b1734485893486bb08a41ae4543844e023403843a3844e0e8a117c22f140229ca0afc22902be0494081433d844e0cf22a0cb9d165229d458742df85be2e7229ec7b103a235246a386d901ca10da153c2a717350eee1dc8bfb077514e60158039076d14de0c98bd1032914b62968b9c866b0cd45ca45338f322e42297c79f172114ae2968b9c8a4f149c5ce45298a5e2e72292c8151725148e4088b928a43204c5c9451f901e2e4a28ec0071169146e3cd8b908a331e745c845178002230a118c23115c1145654c8b98846b08d45ae4513800a2412288c959172908f611e858a8a1f08ac33a450d93922e5a097c12b025d0a6e095829a8a17272c5cb450980061832281c22f14e514064b18b9489fb25845ca44f192ba2e5223ec47d173113961148102887b08bc21e44e3845a1cfa26fc22700e106de0db8b90890b12145cc448189022e62241c483173113462688b9a89b308a437c4237846e2e4a11cc239172508ee11d8b9289ab2a745cc44d3953e2e62267c23d16e513365888b9c89972c545ce44c9961a2e72263ca95173112fe58b8b9c897b2c4c5ce44b3961e2e72256c52917390ac6113861c801300242cb42a5895a12cc5d3426185620a946a88d53047e34dc69d8d2704c202c668680b11a1d0a9669b82a4896b218c6238866895f37243d58dca861f0c3c5cc44a18896083a244c0090b2d11fe112890b0be2171223dca0114122ea223bc4d11735107e20f8cb6854b0a9469f438387063fa223ac3831fcd10262048ce288031004679447382aa056c12b4471972e236452489c688db1e5c5c8446b84322f5c10e4465972e105c230c8d9139d0d1e77183471dc9117670d88211c3911665cd84e109f610fc268444f9e5a27ec797444d9c36209c70e443b807e24d221ccb91113e179c3cf44378f72076421ac221000a087a218ce5711463952217ce291c56386c70e8e0f17de381a216cee312da3b92213ca0317511096047808d084320345c943fb913e21821a5c68d10c10cfe175849e85bb04a424e42ab85ce0fec11041b983722e42153c4d117f90a864c1898705ba2e7213dc0dd177a0362132cb930caa0bda128c1fd03f6083a125c6550d79091e19f8b9c8483046413f8190825b032c073892c816f08942e2409d9dc60d2c772400b848e1084120812d04b635dc12582a70542002c04e825104ca355c6ac827b055634346a380b719bd0aae6738cfb0556343c6a486b119e10aae6848cf71a0e34746978d371a810a861508d17055608fc69542a7855608fc1538d2f1a86002c6ac442182ba3682123cdb31b6210841238da28843096c6b982bb058a0ace0ae8d9e84b70acc21082a51a86096c1538d30884335541528d371a7d0a9612d8d2d1a5609ec130c24d1a25096e12682a11a3109361528421084a096c130841f049910962048ce48843100467a441f883e32cc2fb8cb4883f2e5420f8cb50bea32ca20fcb91196a012c659441d9cc6001c732441b9d3a001474f441988320c6c7564419972a243475644119eb60d047ae440f881e2e647dd8ac11f71103e7dc838f1f750e0e1c18fe507823f8a1c1c38317391036802823d200d0aa68068009201d0a9e1508d1d055210041288cf885430a9c2068409054110362008cf68813337c0428ce082bb36546cb815d1735101e74882ed1d1d08ce1198b92880b386c12f8e1c880333bc0478cf087ff3b747788ef31dc63b9476b8c031d990ff646b89ce87f7234c49b43f9948a29045d443f3903a206c17343ed9726192435f812110250fa67cf84b11f410f965c88799028603c411043dd972e0f3462d89cc87b7040409986be87ab0f2441a8312879b27145cb41db83b62e9a0a1cb91071a050c3cc43c9906e20ec17343c79722229438c838c878b3cb47978a0b172d0f0e5ce8b0d18b62c5212bc36304ad0f062a083b187622e621dfc52b1739053644f86bc82832e440a0814d0f2d0ec6595854517390eb636080fd07531b3411041e183be078410743a5829e04440df8196874707840384201894e12a410f41ab835605dc1008ba88157029c055820e8743117c22e820e873f136c2738ba6873b25dc4be822087372e5c46c8a3713162c9c1cb40fd8d8203f435e4397938e2e5a1caca9717310e4e122821e8723281c5068220871f138c5cd438d8f2a2e421c5cb990952044c240438997361344600438785c6129c1c2c49f17b612621c1cfe31fca2cbc5cb438191361f74433437f97b206da1bec82d17510dee6e78de486f3386c1248e1c86ef297451943718c92204a1b7cc290d8d0db63a1886a827704ec5c9436b939e2e5a1b0c71910190ca659d832886bf1d1c1aec6fd0df10d6e7e682311f9d0d6646989ce86af2cec5a0831286ab2c446278b1686a73c1c78c43519ece08bc7b443439fde0d0a1a7c8d917310d362288526868b205c5c9433186623fe21a1c3311fed0d06532843117290cfe2978beb0a4d0cae53285f306550cf633b861c8677111c5cc43398f4a1ea45d443379f3e12ac7d0433592c630ac4b04333925e315c49643319fe608d47fa432f8fce1f94108432d90ca313c435432b8d7a30dc35f41c997260c7440681c90653) (ReplayFast.packedGroup 6 0x24dc0cf836a8e1b309449a470b972a0d042f984f086b3281c1ac47099a92351c07280eb043d1c0626c82108df3088416d88e113e11bde40f8ba88deb3c9479b407380e6137a379cf371e8d0f9604a809101860f92378cb9b062d1bbe06580a50d7d018e0318ba68ddb2e54173822111c21402375c8d512650b9655f82e48dd316647bd86dd1f121b9e7cb8fa68dcb05945c846dd8b421024198843105660d0c16244a389462e9a36dc03f06651b4640e82208d730a5c5d346b588062ffa359cdf91c1d1a564988c5112650ac631482b08d072074290467f8b96084233dca610caa17cc35e4677872a059c26946758b8e02da339cb930e2e206c292467182e6051c292466f91b2034649780d1126d0e265cd84e1071119b6365864b0d8519ae5cb88d9166e0e5a2aac5d5157e24ba1d8c5550761184e5cb862f0c2519a65cb8b3708e1199e43a836c8ccb149c2b58b928cc702a4056820e847308dc5ec82388cc3084431c80b683f307e40fb85e48cbf2e4c29285210e2e1924173465d8e0a2ac4263465b8aca15d42644659811e1af232bc2ed13d60eca323c19317a606622efc16b02da095a077c2e71052177a076c0ef01da2e9a1e0c75102b221821dfcb27173a0f040f183be8c87218462288668c8307bc0f685e4858713a408b82c302b60642161c4e9022e0b0c31b81908c7b172405b46398e9e1d34108463782aa083a31ac8c911be145a319cb91159a1ea4299462b852609aa312c51109e2060c1f246238e921d1c10846218b9602da221c4450886083a30fc1090c3b0494272461b8152181a1d1c36701520e8a30cc1090292139230bcb970c522cdc309461581fe04843614613972e23642e14611919a145a300c0af0c01078610781e10205128622b843f08a22e6459484b285232e4414882fa86ff07a40f385e4836b2e441bf81b485331124250429185220a645d3460f912621c4196460d8226065a305c89b172518265ce856b0a4e07e40fb820e8c0f09fc03b80d48c0b063c5ef81908c0706fc0e1821e8c030a4c13a814b04d50e8e0468077074517fe13f85fd821206422fdc685056117e65248b968bcb0c7c190820e8bc329d453b82108bbf0c4c41182e68bb329d42e7c8e30a2d171679c8f211e123c422e1cb97146e0e5a2e0c74310ea21a22dfc74f0d262182109c25d042516f67c18f9285933ddc7a982c88b773cc47a045b99e1a3c8a2dbcf0d1e3d16d67748efe8b673af476942b99d7a3b62151c2a3057116c67108e348b5f388471d45ad8832382a2d5cdf51c1516a66fa8e10857b0af46f2415d82ba37022d3cda71b8116960ae8dba883f369c6dd441d8836107c711441b8832107470644198832106c6fb4419857a10646f342bd856a0af46e842b582ba0ad46de42ad815e1d3c34a83fa82bb0ab40ae8da8886f1ec40e884368b471d3c44f868910c10d7e1148a770fca0d7a2b1ca6b0c81157e56a870e88672b542ef4411969e1c32207cb6b142110365b5872287c310cc1f0424d849a158a14ec24d1a760a742078d4e855b0934156840d1a790e0e208838286b70d6c2af45a18822157a2cfcf9d1f5916767cd8fac8b373e747d545999f363eaa2cbcf7d1f1d16567be8f8c8b273d2c20045919e563cf22c7cf291e7916367958f3a8b173ca479d45899e0e3c6a2c3cedf1de916167708ef48b073b7c77b45819dc23bda2bfc2c71d91093e720824e8afb390c127457b9c3238b22bcce171c5915de70c8e2e8ae337b4700456f9bde380a005c00b1bb915a60058dda8ac734ec156424d8ac6093468a45639a2234a2154cffd05510b167fd82a885773ff480042b39ff6400212dc25b1b890a7e12d8dc28017096c0058dc684c30a7c6d5425b8ac60acc16282bb04c2096c6ba4563853e36ba2b0c29f1b590aa67ff82a886633fc419843839fc20e0a2afcfdf070511d67ee847488633f6c23a435b9f6e0d6a208cfb506b510267d98408880f3ec420344019eb21002165cf5705950d467aa835108223d821a8c3511ed90b1e74682c685833a2c16042bf9d120afa15cce850571093e729824e856f394415b42af9c9e0aba151ce4b0545107e704841d9be6106e6f184199b9a0af66dc82b582ba3692156cd4d05390576207815d057a0ad46b68d4b055905760ae8d98881f34e4206cd111a4909b6652826c859b328c13642a9859a0aa4206900a85530aa480942cd859a103c2069008881f0aa4808435b86b63f2c2078fc086b70d6c7ea440988123f242078fbe88130d6c7e94407880e3f1c2078fbc880f0d6c7e84401880210447b2440186a23dc2165c2cb08223d8a165c3511edd0b2616484111ebd0b261a88f6a858f0b1c16484071d350b2620d8ea8858f106475b42c185820b1c2038e98858f106c75342c188323ad215fc2bf0582101c74b42c188363a9215fc4191d650ae615c82bf080e3a5215fc41b1d450ae620c8eb0849f093c15c84311cc10ae620e8e6e856f0b2c15b84311cbd0ade20e8e6c855f0b2415784311cb90abe20e8e6a85470b1c15184311cb50a8e20e8e68853f0a7c16082611ae20ae214fc15d1b390a7614e82bf056e0abc6b7429d82ba366a136c2a30802102414f826d053a107a2aecfc309f63f122abca770dfe1f5426c4123972a0b9c110893502fe0b3a081c22902c2048c081455384e2045c10d44279e5a))) (q (ReplayFast.packedGroup 6 0x3ccc1a8c83d1e860d42472caa71f4108e611c8b928eff1e9c3bf48dd913621b23ecc7db0fb2084246dc01f003a1c22407cf7f1f0a3e642cf85a106621f1c1a18431101e102246acf250de71bcc16548cf885a2e522ddcee318063b92164c5bb059123263a1889910d1231e5ce84ad181614aa462cb9514ba21ce2f984f08a47223c43988668637218461c886884371484620852282af054c0ab820e81d30c6c4868b9481c7128c07180e9040100d610a8035043520c65c98e0508ba1fe67078e24893713e424d8bfb11650ffe05985e487270ffc3fc424384860e4a296c03d04fe034a24ec49500b212720f1cb9d0ace078c29642f79726194c3f182f6889b386c70e844d10622ea2461cb6704220cbc34888608f0713743c1442f9c5610bc7028e0e9183103439a8220917f12dc5d347458e8a11fa0cdc109033522f613a819283af074c0eb8ba691773cdc7d38f471f2e0b2c45cc83b1f11229e0aa88a6916f21e455e84ce916b13e424a48b389f21272349c6930d22084230ec1610c3922c608c84c6915f226c21048ab91562e62453c4e9114d22b63068003043d22ae28a8c3f09a522a600183d3043d229e01e819091432ca458c489d84fe0852387cb990422178438748978c7221822dfc8990b7d224644c85c0890f046c0aa84e48227044c254848691132e542168eec910f24dc068819f044100c606a803101ad1dde5c888970eed0b4e5ce81f505a51b2e6e48dcb03a2076410f43a98d960ea2026c191009a064a441c12b093117de2f986c0820f041c08d84e480bb017410f404b809617dc5ca47d382ae06423e6cd37047d188634487490bde18823cecb91023e06fc0db471d845a0882021c04309291b762f086108b4b2e5c3ce850c8abb15747cc859f101e1b7215ec67910d509b63e68db504da348c2d28b9106f61f0c15e46e98aba1c743e98ef31e0a3bb437442618f9a36dc5c88da30ec209846df8dd28e3f157438f487f8aba1b721c1c55d0705164e38e859285931f4c38e82c8880f157420343518e3a0d422b0c7cd0ac10a8e25282a2857f129415f441d8f9a09b420e8e3a85831294160457f894a15fa14fc7cd053d21963e6826082bb09b43e6815c84b71f3412d45ad8f9a09b42d6441b8f9a09b420d485184da1f342d2484b84da1f3420e8e34907f1f3413682bc856b1f3413682b4847f1f34136823e88331f3413684191c2115c600585708adf002c2b745a18aba16821adc55d06b510262ae84088b2f1f4c2cb45958fa61652165c71d0595100638e8f4d080120f63e98f7890771f4c7bd48399496133a41bc8db172d20d609384e4906706440138196847704a411d482d82b22e6a414cb9704221fa4465839682db05ac0b6820e90470de4714482184ea05640c840db81b62eec06c450b8a1a314428547e99322264c10846658fb61fa4332481f9c36097470e4817973a1f745a184c8902b0464383821c90271f741c0889b188a2182408cb91113e14ba2b4c5e10ad20842407cfa91f223e52406cf9f0c1a3e82405c27f01a9201e04283968ffb035c5e080da848b01f4122821c8ff33b3c5ca8ef11de61fc61a387ed9dae3ae476047eb8a9602a42f247d791361f6c12647d5920e242c108456997322c9c468839480171f342b4800b0ec236d2005c29f00151f4e5cd8f7308ae3dd23e6cd69023235aa2aec55d173512962528b968f8f400c15447c3895e368a3e0c4f709291efe01984e10f7b045c0c847ab941a0f32306cab1155e0882030c1bf0c19017e030805f07711ea65ca82cf02860b9a3d2c08f0caa0eda32ec65d17311e8e27c8b9a8e1f23341ca468b81ea027c10846878d0e1a2c10840e18e1e2e5a05ec0bd01c21afa05dc6c301761af23cfcb430aea0ef2341cb930c921a0a3cecc2d06d51e6e11085e907591e6636586490d85175e49a89370bae0e3c0c8433d8c9e0cf21c7cac1071e2e6218ac315172105160a2846c8f2f08041854073811201ca36bc6d70daa2ea2375c2e70dd608823cac495093a0b8c028c051043d1e4e5c887a30e2e098a374cf031e2e3c94374478f85ce088446a89368f1b04ac131470d8e1a24da3c5c4fb09e10d261a4821e8f13159c298478389ae2e9a3c0c12b09391dfe3d182208eef1e942994517918e145a086c10d01f61afa3b7c82d0a41103670d882b1c390dc62578db7083d0a765c982e707e60dc2126c64f084108fe126823f05390a6e206829a8edb00fc2ea80d4859b17a427e426d859a00fc13647679d823b5a012c0d901aa14e4012821e8ecb3e7c5588fa08ec7036401280d48ec337240e38dca8ebf3cb41ec8f2e8ebb3e147ca4759905e08823a5c07d04011cfe6e487b91b951cf6707873b9be237e228ccb9117261c5c28c816f06891ce65c88b930e2e14940b785188e6f14fc29847359c3620bc70e43919e5a0e447974733822e120a398c521028a1082397cb9117261c5c1a2816f08d904761b5811d072d1cb646585168a0f141c5c8472b83e207cc107472983ce07a4107472789c22e6446c8ac101a11c965ca84f118aa0b3a391c5e909e11c866e487b11b951c7e7c883370b323e5c7d386dc8e3b3d3c2fc8f50894b39fc46d8e8089471294251471b91b22a82137c27704de2e9a388cb430caa09940a285208dd316442e285931e8e165416586e88def206437b470f91a6) (q (ReplayFast.packedGroup 6 0x1eaa505c1890a0127f63d887b9044127ee084892a93ef23442ec466d913e19b23ccc099012e0ea43638c290f3127d670d89c11c3927ce08484e493df0d9412349c7819a14ca4a9c6950ba20aaa3e3c1170f8d05160b781449053291c41448239e5a0f3c797480f972217cc1e34501972a0b3c6148500886310c41a147c787622c9c23e471f850609c4431455d938e1f1a15ac9c7058e157438f89528163208c05882b48dd3271c40746818d02271c374426d8162208c13649e9938e1c7a43fc9c710fd16d634085b4883b02c4411841c8b131a042c443538d020d4a0aec0b102b916b605888230b59106e0588823083521460588850909702c4411884a907f02c4411883e847f02c411f437b90460dea20cc823016210622b8c8230ae1002e411800b1bda380a198c9c706610d0e4e3834293cf1a0478149e5904637aa13cc8231bd102263408f0480eb022403a84de838309e40e081968cd7291c33543d591360ea41b7c36f0d850bbe1ea82ef06251abe33c83a90d5d1b4640d86d093c7042c272479b822e14fc23e466d8cf22984336879a80c71204031847d00ce1202300c72b0c0127861bc8e048c1b2574115860c93bf389c6f885aa93b71aac49749d9964e2e5a4eac12b092f257424b439d8ae60e724e9c6ff0f9d095612a8ba68bc7178c33a45af8b5e0aba4e8c12b0719273e5ce8b2911f913b62768190939b042c0c849cb973a262c48149c99d9a16ec76749c79fd615d47f6456f904637ac2b749c59c2a10ba4e1c2e7172a0c5a436c639113e21b24e0c25d04b2087a411cddf03ca37823efcb931c0e384c41141e58fbe07945c94485890a2f5c24049a1948e26824dfc8b91f2d18de0ad8636937b16cc4ddc5b1054526e6223853f0e6526de6a48d470dc61b845d447cd81621f324aacdfb1c1e25524dac0b51db526ce5cb8a470c620f324d7c3f9126d1cce5cc84e10e6526b6107808d076526ae22383650e6d15ee223857a934f2e5c51b836a9343172449a462b82ca18aa4cfc0850a19267608c811707291f4e01987d28e3b0f4c503871c933700fc01e8934932f0abc7128e38809f013c10f4995807e24d24c7c17108d926265cb86311311165e0938548855f165c15742a38b2e0a8a15bc597056d15f62cb857c849f165c127498d85d60cd24c4cb97165a0e5a4bfc43708d91c7638e821e8f1713dc3c5497d806e076445e497b8e32155a017c3bd005e0eca4bcc5650aea132a4bbc2710c5525d65ce8b2d130613321c9cedd07250bce5ce898b05e51f1e7888f270b22239c2cc85a106621f1c1a1843108123e9c7cb88b905963cdc2e28973889e3c7239dce29085e117439d4963973a1f745b28b410979258617382ab0ba61a524afc53f0aca0d940f5853092bb12e425d821e88af115c5cd48ed8bda18f239ccb910bd623b228ccb930a3230d439c495b972622643ec82110e320d124accb910be6227c0a149579dc625cc772495586f238924a9cf7f1f0922b625d88ac8cf7229433d494f8a7608f21a4c9b7136a0e5204ecee31dca02741a4494d90e221f45d4494b8bd61e9c2994949800a0882456c4b91159251e3e084f70093012424f49458ca21af23a0c07f01061d0437e8719127d0e7609488b485f73b8c1ce8ee485272e44149816505f5165e72382831c89096e2cb825b128236fa12dc25b1bad25066e48dcb1b6e2f9c6da46819df60da477c463d8d0218f249fc5e10e0124b636c86df044124ae0ef8455106924a601f827f0331182e451826b03ba182a493c2730061249632a80ba924322643a8886085eb159c17a44d59732145462984d4923f1a143448210923b07140e08ba69237059413549199e6e0b2c45c49179b46169c6e98dd50ec236d420f41d1822207440cb462b83ba18aa48ac8a305261482489c67910d924461a88f331e6a113c78e85b68d9f225436786c6921f114c22a80b29077262c41d490d84e20e9245fce1b04b2387241dcb27097d202e44d88608af72e7429f88c68aef15ec2bb8e1b1c3a384c7038bef1c091f3e5cc8b2907291ede51b898b14651ece139874583d609aa0f1c3b1164e078a25fcb9d0966313425f4595821e057a2c9cd37016208fa013cb990902065c0c88027040112962c984a48803100425242bf88021652157c2af057d0a7e14f8dd68b2f096c6ec44a59076165a163c83b1f150b0616084a5058e3b2a36ec2c11d8d02d61608ec4816702cc05a4507972e0e443db87b3084d14162828b9515a2141a1bfc27306fe08522b4c0870db915062b48b98890f09cc05781650c5501165ce87d10a81010e02284c5008504160828486857b227c15e45cd8b92173440547118e222e4a385c4290e15195e2ba86568bb3265c2ec461f8f9e18a42fd461d8292187a16ec56705b9172e2e5874487d33e7c7d083e9117d150e22a861c8a17142c5cb41f383e602cc1b385428faf1f5c5c94289810a0a222d3c5610b4d241618b8a611729240e59684bc92032d0c25e48ff88a6115410748fd8fa212ca47dc5d1126923e65938b9c91ef178426642cb9e8e0b2a47ac5f3071923ce5c888990c4923be38c88ee816b02d410748f193062e72477c6ff09b123b63d3851a91d72cd426748e983ea1e2226fc0b309bd155646c855491cf164c2ca45f58f7608c215ac2b5107e0dec3b08db48097012c2fa8b90907b) (ReplayFast.packedGroup 6 0x51459c81408e4b1c944824ad5972619344fc8ad50a412ce657b852496630f6c086850a95cb2e442f989071661221e08e888706d50bde11382f715ca179259ac1450a49075e1e981d696631f5431c83c6965f2e4c5c888990fba176431c851886ef1a341bb4b2b8dba3b6a592c0370a6d2c7e2f582ce963b2adc19443f3972625ac1f9871d15920d12573cb930e2e206c5734725972a0b9c37685eb0e491c0631c8700963730d41a24b1782aa27ca58ac185044127ee2b486388bfb0e3c27484e109a60e540b38886864f0e3c49b42d982aa27ea0b8c2d9064e17f20a0cb910e2e0504236817109a9231e1d88b27118d2c4e128827504d52c3e1418275161d12b63e286d10ff50b161d88b2709590ace15982c49623103c5074b0f8f8a22644354b0d816625da576c6cb15252bae313839695cf0d1461a8672906320c452147af9a9224b46a347ad8f5a1ebc5d44ae58256285a570c87705792b7e11f841e95373b6c548cef10fcd29361b28a9a937b29344de8e2506f6001454843cf9db63bc4044858b079d2b7601e841301a903b66a480ed1a8d2a6e2b28526879f3b5c3f38a871e4a2a6a0ebc3d9079e075a349c5b9122109f613e804d147e064a348c6910d2618e44bd47ed8fda2a1a2d4cdf11bf216a45264adb9e4e3cda545c2ed070907566e481d51b9510166f8841b1376278442542559c363874202825495132a246e447419f3e22b47d045959b9227f46e5432580d208da03dc08700f60c922c4c08b0fc21d022bec44503ce1652160c57d0581093e12782c08aff15f42bf4331849e15fa15dc33105750ace19882b2811302242c449e581123c5a3f3c0891e290a7e14f89e484b7096c4f242b79c7e0ada13ccdd504f119963f386648b27164c5cb4a3583be2a2a3d5c7ab172d260651a8b968b9f26042e749b9806e03ac06e495f8882257a476c74f11d90d3e274838f09c20d3c199483b90762e722b4c0810ad1121e0ee8486910b0a0c442466b8cd62e5a4aac9b9173118864858620820b1154082428b82320a2a20ec41d149516c64aa8a4a854716c41514ad981fa0b9a3fac7f50fe6142a56bc1ef00ee0852559cd491a8e2acc38448af972619544574653913602ea0a4c1490bfd0ac632982b092ef052c4bb484b90960a8a565ce250b5d1bce79386f2883b2b2c4aa42af883a0aba10ccf3704312b5608a850a8dcf16643734ad386f616a253dc59f14f516c62d683790b612b462f587b90a6506560cb8bbb032909861308278922f245c13c49e79dde279a54ac67911362a52565cab51c492b2604783ba94d3083c39588348657229419544a986f612a46e546459a92351c322870883af075c10f45938c5e2834285456f9b46219412d856f13ca37f42bb8e131c5215f42bf80af0b2638c448b827914d1202e48f880a8c3f193c30f4ac791a6259449a4ac3965a2e72560c42d149d2ad622e8e068953368c2544ab3800a24b2323c647033204641ca42c7858e3e5a53dcfa710fd22266d18b911b6e1d8453d45bb93ce16ec4444ab19dae2a1a54ec89b15392a7e394826a953b1a3c057886089d72e6408b84eb0a9a11f2526ca4b06f23892505cf2d1e5e27be1e783d7174d1d2e5ca8ecd085a2932276c03d09d914f65ce856513dd06960d28a0a81c7128c071840b0e9512a61bd80b10a7a3722247c03703311236247848d0952017215acf2105692a6e79b8f1105963c8420082b5907a0ad254cce3d056d2a5e11383c892bb3e7c4ae8fa0952b1f1443b88668e3b0f6438e4a939ba609e2548c73f11812a3e0a98596935b095c4d64a8d8e5227ca374c5350a6115767bf8f1d1e4a16444738b991e22171479082cb1efe157445c8f9f1f421d9437484bb115220f2545c10910692a2621b8dca950f3bb44f34a85807a22f2322c22d1259153e322854e94f7107c1bd4a7383da07bc1074a71807e00f44974a3f9e5a3cbc50d83d7079e075a4a9ca4712a508661658a3e842f085c5e8821894df0dec6fd4a6d82120662535c37b0b5529a66fc8a4e937b292c712837b103e1b2a3cccf2d1e5e1d7c38e44758c921e621a1c475068516d64de85b494cf3b0c76b471d941a1c724e8c9d1046d29962d589ba94bf0d447608f331dae29667908a559dda279c78847ab964e1eaa529c9f5000a2302528cdc91b961b2c11589fc949f3c74709873b1c7a0adc05a8e0f1c4a161476d8e391de20abc0448ec10b12293676b8680949737ec4efce051062383c4ef4a439c720aba4a7c37b1bf6383a02ec3bd005e0172140c281129d28fe2cc88b90dcf1b9c43f495385ce254a51ec5d1126128e65ca82db0dda08841738c550a27234c2894793972222643c9474b8ffa00dc3a580da946b2364593811c8c1b3e7c3068fa09297252c5c84a338bd614ca1e4c91f042217bc05b42ef87920bba328c6510c3d28be1a38eb88f371e6c5cc4a2b882a08f2514c5b30b69289e0c2817f06d528964fc850a94471f1c5cc48fd973a2cb447e4a218fba2322192c3250679287608784e48a2f237c28b4a158fc21c6426c4485890a2e62468cdb51722214450a45cf91a2173a335c6310cd503061a083ba817f030405f4a1b8ebe087c50ccf2d07a63cba50bc1ed13e528561bd87c3016102fe05f81909427047417348a99e5a3cbc3af88a907212846313833c8f5723641cb462d8c5a)))) (q (q (ReplayFast.packedGroup 6 0x1ca408485ff09ca065c01f899b02561a54522846d156e1ed40e44045973a37c47eb80451e7e28dc5b3890906ed01162168b91061a3ae46d1886504b6002c6fe85770662161c7848e051c263ebc6da8dbf05763c242168db51b4601143e6841e85773dfc08987cd083d09b65cc8f8109c20cdc08b87bf07163e44242802710663c2450d831f0922207c03e8e290afe161c1a9858b04da3cfc473856f13d222e41658f371e4a1f9c7788edb016a2a6471887290a920874156c5e504ae00b4038426d87ee0fc424641d99182000c4fa413384da16aa089c3531f2238145c982791bf21cec7078a99137a02d45218edb03b23b047968f2f0ebe3b5c50687410d0101165c8830d1d72368c432825b001637f42bb83310b0e38147098faf1b6a36fc5c982791bf21cec7078a99137a02d45218ec102260f3a020c04500822e6c58f8b9d09ee2e5409980e9055a28dc5b38376855b2e4c5cd832101d202bc0ac82751732138458f8b9d165a2e4444c84f7172a305c27d85f30c3e0f1c299897d055a095c0858821004e065c01f822b13fa0f2446f87a8855b13dc5ca84fb172217cc0748b991132305c0a183e3091a1212099c045008238146d1886504b6002c5c9845d0af22e6c58f8b9d165a258c3ee8b9111323f5c6da8dbf1c621f34186854d083e3ae413c83311bfe0d2c78e8f0909ee2e542168ecd0b0e0d4c5c9845d1c0a384c7148a99016a3b6c77887e71e4a163c5cc8f811f5e13ec79f88e70265050e201834116621892099cb91113227bc48c404580823ebc5cd84f7172a03a4022885d026628dc1bb413397362174421885b06422e443a88b9317362c7c5ce8b2d097e02bc5cc84e10fba2e4444c84f7172a305c27d85f30c3e21b4465817d0a2214041a081331732042c240847d092208242a4413384ae100c524811d06d60b9c38b846d12fa0fca022cb9b09ee2e540748b1f173a38c40228a3716ce0dda022cf3f17222e6c1868eb91c0a368c432825b00162e4c22e857906622e6427b8b95066e3e042168b1f173a3b347eb8db51b7e187c7c886391196011469187cd083e09e46ff8a4f057637ea022ca47131101065cd8b1f17262e7446c8e051b46219412d800b08ba15e4596896309ee2e542168b9111323b347eb84fb1b6a36fc3e6841f04f237fc2c98b9b11b22c7c5ce8b2d17261f745c8889909ee2e5427d81331e7e28dc2e18b671212185c309883b008a2a042f086910c7217c415680b7161e19d40a180410f1d04ce5cd8b93163e2e743ee8b2d12c613dc5ca8b91113213d42778c1709f604cc2cf8b3901d20c3459f459f9722044c2a689ee82672e6c5c98b1f17223c742cf8b3909ee2e545c980af1722226460b84fb0be614cc17c812b0265167e5c9845d1c0a368c432825b1b6a36fc3358d230f9a107c13c8dff1c2638a4784800b0af213dc5ca842d1d9a3f5c5c88e3115320b042c38faf1a6e12a42d88a430dba0f3c7608eb90619164e7bf85930b3e2e74596885d0e9e12fc30f85e08b3f0c342cf8f3f134e2d9c48486170c2620ec02285e10d2217c433a8143162a1c922cfcf1d1d7202bc7bf8da310ca36d46df866b1a461f3420f82791e1213dc5ca842d17222e4c44c8ecd182e13ec2f9861f0a660be4572812b167e167c2604593972611747028e131c522e743ee8b2d1f5e3f5c7188a9905820c3475c85931e7e2d9c30b8a7b1075167e5c9845d1c0a368c432825b1bfe384c714800b0af215fc2c381591f5e25f415d8321063e0d4c2c588e702b23e442d882b7016a3b6c77887e71e4a3cdc1658729117227cc7cb85e504ae167c039887f12ba3e9a53dc5bf0bc1164e2c38b9308ba38147098e2915323c247c88f1d016a0764796875f1432164c365837b1bf61d0452741d99db63bc43f38f2506a63e442c588e7079e3b0452185b11e6e0dec1658dc91b961cfc45c81d91f2e183453d4b3f9722226430f895913de0e4452283e493df2e442f989590a0e14ca2a6cb6110f221a2089cf2f1e5a13843a8827f022e065c4198a1b039a044c2a689ee82670c8418f815904ea138408b8729032e13942f2825700e604cc21b4b39973a2cb442e874f097e187c2f04a2b8a9a28aa597c64906890aee69b84a885530aec1544919923227a21f2cb9111320f942f383c70a66033449a88cb123e198258fc1411732111c270879a95cf1ee42364ad985ce2c7a462c89f172a24243468a5d118a17cc56c4ab5972622643e28ae6944b2e442f98a61120a19ec1e3891e82832e6c27c8b9b182e050250bc64f0d7925fe59b82f6928b16bc55a82ae920b227c3a68639123e251239bc5f10c7905065cd814105b20e8c2f24725972215a431c87a8877b0bb44eb83bc82832e6c0a04133966e2364317811d0cd2142c08081330be61b1c35f868f0a950bde3178a24828313ec5c984f7172a0d94074853d0fba2c9c2b28b91113209fc46c84c50982190429887370a7614d40a08b930fba2c9c5c88899172a23645a182f7165e2b54392414182820d945c98899130217e42f9864916621fac2a58a170d1e04ac36381210639050648285f90be60504173870b09e214043f582ed0212285c0178197025625fa482c4c1098a0c345c987dd06ca15945c8889904fe13dc5ca84f509f60dac2f9814105ce1c2c21d85010a6e013417681d7077905065c98b910e2e) (q (ReplayFast.packedGroup 6 0x36fc549841f06f616a46f8841b055e27842d74957917e2aca26ecb9d164e255a142c4dd050a28aa44ec1171139255e2f084b29207240c0d8421380fa084a470c89b0fba23824a4c27f15b924e61a9858a82e705cc58d8670896f21f425b46b9851e1ae2497c62f0959246637b85248aab291c2aa48af97261f64457491382421b1a137c26f04d5240e02981b692032afc383830e8d8b1b1461d86be91db291c2ea833287e72e7459383f291cb049412b48e190f6244a46fcb99157e1bf453b830e899f2e743ee8900896f291426744b1896e12c45d348c3973a1f4448144cf96c22c8c26748b390f619e419648638f8a226c435482183da18723fcc76115251fb67d784088fa7047c45947c791ca3e7a0f7c1ef00e108ce5c98567025208ca11dcb930ace08ea3decdf90ff2290a1b8c5a715260dc413c424b9136092a0b0c16103da049450e47a990c630ec434476f814604e43f445b1911216c22c1cecd172a161c2c18ee31dca255c76d8971016a2304392ce25056d1c56415894913811a4652389da8d0302d454d45dd9db6177231ec7150df624fa30bc0930e0a12b2309c5af0bbb3c7427545c3807a104c06b40419e423b0c02045bf8caa14822cfce31149d164e2058423080515be394891a89f713ec5cd4027804e13e45cd4549914603f228ccef10111144e78485b6880b26ec22e84048a0b10142d6845d137513ae5ca8eb9085a3b0477880890e950d1e2708271068d12a67668b951c0a2e4c75c8ac089230e3c274841191b224ba1f2c8d912710e2e56c8b9486ef2a04497434b972a3b342168a28868f045c0cb42f98e6a074640f8a88804f0744013834706ea15941238c1717350746013834717222e4c2828b0b132626445818639173613dc5ca838b173613045c88505004e264c4c8834716062e6c27b8b951726305c1a586390be60f1c1e487e911da00fc5858a9d1132247c11282f9025614cc1ba831f04a207421a3c347061a2e6a1a3c347172a13dc5cd4347868e13dc5cd434786ee0d1a1c5cb910be60f1c4054377982e2e6a1a3cb93004e14145ce834b1f5e0d1c7188ecd085a3ae40138b9d13262e444c8863913063c744c58f3f17263f5c2828da310ca36d46df8e0504b6002c69b89590be60f1c11f87e9123e107c31e85e304f2348c1c88dff0952384c2bb85b10e760cc45218a990b0e3b0405a83cf1e110d2e4c98ae4868f2e6c0138b9d13262e444c8863906d22e4c44c8505068e2e6c0f481e70bc90d1e57285f3078e0be429987e90792247c09588ed015e00fc26081d184e22e6c0ac81d10a6e01cc0388077086e023c06e86d90d8d0afe270811710410ab652385c9066509b61868b9a83932e5476783471561009e0138b9317362c7c5ce8b43182e0afc5cd84f7172a10b40138b93163e2e745a18ecd1fae305c0e48f3f0a0a113c6d188651b6a36fc5c88e0504b6002c1368b991f0213843e388990fba1f3420f82791bfe384c2bb873b090a045c7848ad5094e12ac1568e3115320b042c383530696290c2d8837b0e421cfc52882e705b62384289434b9f5e2e6c36e8edb1de21f9c2c688e713d222e41658f371e4e3c4418687ec857f0afc2708b99164e1f7425e42bf973a2d0c3ee814309790ab61388b91172622645ca815910ba03a40cb851915a228e2136cb9b09ee009c58f850517262e745938b430fba13345c98b9514ea28920e8cb9b02b20c7c1908a8d0bc907265cd802717262c7c5ce8b670fba2d0c40b84bd08ae2c9c5cc87c709c22e6a0a1cb271445044e13f87bc808b2af458e40419dae2952013cb9b09ee3b345ca84f5182e2c7c7eb8b9d1e3a368c4328db51b7e38145c9825b085a01046f8827f1bfa384c022802717362c7c5ce804509ee2e540898143146e2d9c484837682872e4c60b80af1722226427b8b9509f617cc17c812b09822e4444c8b950be614cc4ac830d02b22c9c13f80e912fa074418f83210e5227cc2f28257044e050c0398a49043e26041f2894882273c245cd8b1f172601146d1886504b6002c0208df11bfa15dc7028e1309ee2e542168faf17223b347eb8f1d1b6a36fc718830d1d720cc42c3826d1e7e044c08b827f09c213dc27d81c90989044e7bf81130f9a107a013cb991f0213ac27081170716121425384911e1210442b782bf02b202bc3e98027063e1ca403e8549055a11aa15fcda310ca096c0058df11bfa15dc7d78b930fba2e4444c8e31061a3ae4198858706a62a6405a8edb1de21f9c792858f1e6e0afc4f488b905960d2c79f456f943628fc01b818e882338a439d881f15d90fce2f084be87e301a410e42bb8bba131c208828a84db2e743ee889916ce20ec2df8a7714ea230a0e4cb91172622645ca85f30a662e7459389630fba03a40cb81910f6a1ee43dd803f039219244c08a4514820fe4194876e83932e544ac8b910be62e743ee88f30dd6295c5408abd06521332022cda310ca096c00580411be237f42bb8e051c2609fc5cd84f7172a10b47d78ecd182e2c7c7eb8f1d17222e4c3a8830d1d7209b45cd8b1f17262e745938b91182e1d3c02084f71d9a2e5427a84ef1e3a0114718885d097e17845c987dd1722216c2a78227113213dc5ca84fb0be6193c39789c301d213ec5c884f7172a17cc60b84f114ae130446c8b91061a1d4413f8b930fba226418f83210bca) (ReplayFast.packedGroup 6 0x15ba011c1b9004606c2449c27f022e044c5ef818e899f133c5ce481789d22a12267c4cf18c2205a444c5e117390abe59382ae8093012424a487f8aea2d0c293439987323cb2433c41914851f4e10f82010fa50d4679a83508ff71f4445047ef964a087a3efc7070f9d075e1eb81d680c3053c03047559652178458c4753829e0f045c8434990de223c43341bd872e0dac3f78349037a145224cc38509322e440958700877324243db403992122582015c03900560ee23a5cdf90fbe385439d406189c2018231ec34114b6100a313c07f0c7916a621482eb005d127602585f31205107608c8283007e1dd40c844198f9a15846df8a931bf6106420e837a885f11542298662881b0ba4229839c88130e3c187439389560c2a177c40913110abe5ce8b67131612ca14dcb910372127430142199726226c3884205810a142a080cb9b13de27846278b6516c204045778afd040a086414d881d113619242d88520853716c45c9421997360abc22b8b911736053c5cc84f908ee0e3c53b8a75062e2e54186831f064203a446c8219062e2e5418680e91732236438285b1098e19c45528aab111e0a6a10cc2e71266254c30f891f11361784050832d0c020862157c5b1172508160808b9117362d9c4f78b9915fe3f5c57e8aef062e0c3475c8ecd1efe278479f8c4f1b46219412d800b0ec236dc6df8a931bfe15dc6f885b11bf22e4c7028e15085e383c2bf8583040a348c3e688890b520abc15b86dd1d823b6c1c9808905de313c4f78b9902022bf45cd85b117260c5c5778a7714ea2e54206891f0a9d10362f0891f113619242f789130a410bbe5c98f9117360c5c7d7889b04321d94388874a85370c4c4d742199726226c53a8a77123e115c5c88b9b029e13e423b838f062e2e5418f8321061a03a446c82e7147224cc01f861b0bca1874394832d01421d4c2f0875505361f5a102cb9b062e2e54313410182021f34444410182022c0c4c18b9b16ce0c5c5ca842d061a3ae476680e913de2e6446c8f7f13c22e440a78f3f1f5e313c5b28b611b46219412d800b0ec236dc6df8a931bfe15dc6fd8e15085e15fc2c382191a46291c47d82051be216a415b85b11726381420685ab0b5e224a102cb9911b2291c0748317172a0c3447d8369063e053c318827f040a18c452388d90b9226844b282ef0ff61c1435742058fd208a437f85e50cc60c3c3fd83a3071e0bbc5c985d708761b441028537000a01cc301440d881a1cd45298953038600dc1c7853684332e6c5b383171d9a2e54216830d1d72368c432825b00162e443b08db71b7e2a4c6ff85771bf63854217857f0b0e0404581898313de3ebc4958b9b0b622e6c5b383171d9a2e54216830d1d72368c432825b00162e443b08db71b7e2a4c6ff85771bf63854217857f0b0e04045818fd713063c7457889ef1e7e3ebc6278a4b056e02d476d8ef1011208645c9845d17221d846d188651b6e36fc5498a4b1c0a2e647bf8a430b5e38c44278d370d0616b46a48d470dbe03ac40687990b16239c78487e71e4a3cdc16588b90b3621fc7d38f911f2d086610c8f08925716a415b85b1172638141578f3f1efe2e64449cb95085a3f5c4958f08855f2e443b08da310ca36dc6df8a930b520aba2d8c3a305b2179210ccf7f172a10b44958b9882032e6c5b38317172a10b41868eb91d9a03a44f78f7f1732278479f8faf189e2d945b08da310ca096c0058b910ec236dc6df8a931bfe15dc0808fd7099a3c2410c89e113de2e6446c85b117362e441c7814f09f211dc22a83a30bc916c6449839484332e4c7028b431c263e4478e873b0afe161c1a98a4f1c6216c405a892b1db63bc43f38f250b22239c10c8d37047d08664448a4b04322364523866b072e26046f886a50b5624d42d780ef1c39086669182af08ba16bc69b85ad1a92351c36f80eb0db2203410c4a4f9d9a2e542168eb91b46219412d800b17221d846db8dbf152637fc2bb8b931c0a384c39d857f0b0e3c2454c892b1486292c3e6888884331e6410c42af97221d846db8da31be216ac2d78d37081a22fc55982ae92573e4475c8ec1016a3b3478e85dd079e3e7c7d08765097622a2449cb9b172204640a782d5874624ac2f241e191260cb20b3c3a30bc904065cd89ef173223644f08c4f15e607841c784c3072a134c46c80e917360c340b38a3902320c7c1908b91029e221c52781011146226c5c981f9106a04a416a85e4949f059c08c8b9b062e2e5418680e911b20b9c499803f1722291c32085430c3617920f0cb9b1722053c51541018202293c08a81e0949f142c09a81e18a420e8c0f0410181f604042854a399492221a515cb9b09f2114423b4a258faa173a511c39509a6059c1554627973613e446c8a47061a053c22b8477071e0ab42f08627072d177676686dd0bb923ee4b588fa93df2e445cd814f09c2269a4f4c0950ba21aba2d8cda310ca096c5c887611b6e36fc5498dff090e2e4c7028e131a6e1cec11f85b1056d251620d89449097381c42540c794c2192c4f840c5818a031c0c849e197222e6c0a78b27173213844d3474b9e3a1d2a44ec0771139276e5cc843f04021cca4e0cb9b0afa17924dec82501dd269e5cd843f09f213421a5ceb9069526261ad8431056522d622888b492e31f7426447bf84fe1efa4acc969159a0b3a1bdc7cd0ac2))) (q (q (ReplayFast.packedGroup 6 0x274214ac4fb09f22e443a18532851b0a3414a8ba691bb2e745cb8b2d11ba11c2477c2d9041d238627d84f70eee2e5246ec62909b9200e44f836c8a3714cc401851a9103384c714484d91a22992423cb951d9a10b455848399b92372c3da87bb17510d3631188e084d3099c487826907fe04944f9423b91022d8441c42338fba132a027c34d1739008e5c98129004608ec119802d009d20d65cd8316904f2e6c18b48259726226c32a873089db045c276477791ea2e4239dc03500a1196e08788348c9b2afc263462784221f5439b4613843e180c01b88bc8c0b314c49845cf951613f207ec0fd0d82039c11045af8256126a288c43f08ed06ee28881bb09f9147e36c86df0dd513661a08a5d08050f6e1ed810d0799092e530824a8967266c49b838f0c09126608e836b140a0882170c56505c10d362b2834c81ff149407f8420879f2e6c0ac8458872b17cc1ed41e5868a079428f43119736264c4c8862310ea1f4424c87a916c22d9418b8b95079e1c1c5948395157e2364310830f154224fc21f84ab0256051c185849b09f62e4444f85f30c66252c3bb8221155206245d48a57062112661b48317172a0f3c4c989910c461f443838b29015e0c3455f88d90c420c3c55087e9127e10fc255812b028e0c2c24d84fb1722227c47785f312962e4c2b9849905da0c442a580e9072a1e3a1e7c9930bc20c5c3108b94872b1c1c43a8b290c5e026404884ad17262e6c2d8437b8c9a27e44f842778fba2372128c2510a6108f613b823c809f013c08f821e86eb0e3c27d84d0827b04f45ce41fd8bc2273a0fdc43b009906fe5ce899109b904f62f08b29120504ee173833481f303e42708159134d03e607c8b971732215442f813d06ca04ea09ecb9d164e12cc53b8a75123d04ee0ac8b990d1a19e44ea8b9711b209d4342845101f213e442a868f10be07ac3a28821058a0a3c14b81bf173207ec08c813d0dfa114432d85930a6214ec29a839f027507ee1ca8a7713c106fe48f81bf14ea27820dfc67709a6292c5ca80e90e5a06fc07485ce837f2624176865b0bca012424f80770972009209dc91d032d03e65cb8a5b10aa1a3c426815901f20dd434489d502762c1c57c87e9061e08a409b842103d6023c03885e4827703e4228897f03f607f42f240f98cf23ebc69187cd0ac2096c0058b97173a260c4c5830d06d20c5c5ca842d173223647668eb90d1e164c13a885510be28ac59389791e3a3cfc4c88fd701f23c2452d8e05172613e43b0885b02b234dc48f862711be368c48b8dff0aee384c39d857f0b0e04ec01f84d909b6139c1c784090c8e1bfc0df8df111522acc6fc80b113be16ac15b80b5079e3b041bd85af1b6e09540d1842b0911136611484f902b2243429b8241063e0c842f281c30e5201cc10f82e309b104ee5cb8b9d1306262c1868369062e2e542168ecd1a461f342b0825b0016264448f88df122e37fc2bb8eb914b62e4c7028e130e7615fc2c38da310aa03e442d8b990c4e211c42f8a2b078608a43448d371f5e04ec46c8f3f1fae3dfc7c887610d1e21340ac834f0666243455e80e9063e0c842f28ab3126a1ca403880730162270c1ab808f1bf6277c4de86d5104a0adc4ad851d016a36dc4be8edb0b5a2574309413b97322e5c5ce898b061a23641b48317172a09d442a885f14560f0c5938979132203e452d8b9309f21a3c426885b082e2904522840301d20c7c190891f0452189c2f286070e5201c403b8073007e00dc04783a709b2046409d86ff043a20bc41382e706522adc4994a2b972e26445cc8a77123d27561c78a2a89b313644ea84d48fbf2afc3ef4a4f949e2e7254fc12b06892a6e6298934950b09c454f4a7b89c2269a52dc68f12ed13fe27984ff174d293e228831f064209444bf4a4d841e0a644f14723972a25ac391498d85da26323cbc43f0f2d292e5cd83168b4b14342d2808501a928e60478655046d1cb63ea872c8fbf1f7c5cc4a23825604a42104a1d804e13423a2c2710e8927be44c836c93d32e6c27c845109a126b62b989ac8887110c50e43b994ba0ee24f0cb9d08a214f247ec08b0106046408b893f173115be2b78936801310ac0044245973a1fa447e41dd83ba09cc12240978132025c3d749bd86f21cd45c945ed842217b433049af8faa268618b8b94853f0a7c6e4825b10ca368c5f28dca850f00fc14340d181a2288a4c4c413147106f60de8b96836302bc0d84945928a0dea41fc30d173505c65fe81708baf1c342eb4419907e1062433c83f10cd261604989e88717024c1c546178136185a204c4e10811080e10189bc92b325645ca4173828e05ca0b0c45b02c11cde3a787368563261415842f785ee2e5a4bfca4d173925c64bf8b9692570c7c5cd41f788b607dc41a4903973a132c62e84b28437086c5c9435586aa2e7225bcac5096d1c5641787148ca32614328454b882e152a1b8c371122d21ce4398b948e27006c00b86ca8e03008400e86ca87ef0fdc5cd41498292186c1074609807e03521fbc321063e0fdc3808b9d0c120e8c1d04701862e03a45b38b9514ba1a343db8b968a4f11645cc4051890601440cb41e583ca15d457d8526837325c45ce404f8372008c02746fb8e261bec38048a192d614220a6c5ed0d120532028c83300a1060e18b8b9482ff05fc0c189328adf308c49941b184e6) (ReplayFast.packedGroup 6 0x22ec1774aab86f2265a550c44f1e3a3c82526cb9b0022003c0aa838883fb07f45ce441189f21e5a13dc27b01ba2a2c01f8410948705446f8874a8bf73b042fd464d8c9a2e6251fc53f05c2190251ec87910de0d5a518c4c1093d1e4e3a18792945b0e3c4d342b99d860ae23d4caf315f61ea2052c0a512651e6e270879a944b1f443334687964e28c451684bf14ee29d4343492591362492501c457054e13e45cd48cd816229ac46d8a888bb323342ec49e582d21d445c849c98cf20eb24d4ca470f5525ee2708832919f3e7c5568fa0813b0274467494584f220846d146e99b6a1ba247eca910dba23ce4e48ed691d32b2c3b346fb82b209c413545c98b921bea470cb9713262baa45bc74d12f515865cd85e4890b2e6421f848484f3158454982791282107a448c6d90d8521ee06a80df0cf21b4c1b7484b8f8a224241dc9bb0d9629aa414cad3132e17b43f3c3790e711f8e3b08a928fbf1d84535471b957e1c6a1e8cab904610f2e30183cb07a22472286cb97166e14323edc87b06d91f3620f8a6a8f93236451b89368e733814535473797262264210472d8faa184238fca2504211bee4148b96847f08fc549827912822b7a374c1931b7e09e44108da315bd16ee2bd8a6f1b4612bc2dd41cd8ae207320aec19302b91b7677987e68d933bcc4f240899de6022232dcef113c9160636e85808c271b7476e40b5816a16022fdc0b51db90ade71382b68bdb389c521429f853e37f22d5c29f1bfd002e14f800a84b7096c6fe45a784b637fa2cbc25b001502c605885aa8af702c46fd45618f9a169a2a4c7cd0ac108fe11f85a68a23052c309449996ce20ea0abc1570b2d0e261c48b9a88bf12645cb444380fe23f2220c08b0e591066008844287ff247c2f643dd883225121e0ca0317350e2e39c8b9086c314445cd434f82aa117a158c4f911c10abe2208b9c85370abc5ce41df83be196a149cb33116d0a362bd8b9c84d31f7c5cc41bf810e06fa127c30d173508e6048838a8417264c3f141f99146023c36341f794ee1bea0fac64f0fb617ea0b9c173172507ce4858736839f1f2415841cd8aee1b241274193847e15820a8cb931c0a11744404139947e07340e78a0a826f22641b0405f89f613e41c640239542260c57c8b0716162c0c4c5836917360544011868f18762b045c885b1173630ec5c9868f04521c6451e4023826e2e6c228805f1146226c44f8b91029e07e4011405f80be2e6c02585f305262e44430884b0e55017e1148b9b08a2159402f822917361cac206840902722c34430405f97221d341fd83c111d207d40c98b9b08a223a4114856509ce136c05787450a6a1794146808d0846017c201419389a2179427d808d03e60f1c1058238826f2e4c44d82291736064c5cd82290e56102409b813910c209a451e419397221d341fd871907fe29320a8cb9b08a22a842b286e915f22c1c5858b031316316c4c9899106d21fa448f85ef15561f540c9874f01422e440a884f90e56280c204838f069e2e6408c8695135229144b586770dd608ac558812903ee0a6c3f585488327247c38f85ef1736292c22885650faa0f2401f8193173616c20c9cb931136202c54e826d03d6257c0ac85930a622e6413585350a7623640c9838f09b61ae45c883dd17262e6c1a0842b07da23cc27d837509a2191c029839e87bb0f74524840287bb2e6446c80d1126e03ec32f813507b92b065cd872b081204dc5264ab192ca2e4c44d864901fa148453180ee95572e6c18641939736064c26880530b092a865258b949537001c1fc495b879e1dda425c13908111ba6425899313221ba2425ca9b17291ba65cd895b0a7e0b8432045598ab21ba220dc41b10952a6e18b8b9a8dc735243718d4691d30d944744a8b8bf20362425c40510952996009800d14e6227252dc929069e0652526c7e5045228f61b285e50c82287e2128070822b105c50f840281f703ec08a852089670b9c54d890e88fb1c34259405188fa014219dc3b1164e0cec2984a2b8c6e293223ec05b08f9285e31c8ae08ca7247c3294a11973a260c5a183549077115c228883a87731a345b383b885c30d941704a0389c2053c23b49f988ae0a9a4f8cdc91b961c4c30687b90b771d845c841c9839216ec54349e78cee221a4efc5750aca1332477c40d11dd144627c851093a71d4423b49d190ee18c435749cf88a214c22d9ca8713ce27242d949999726229438c826492fb2e744cc84ce92f301dc4a447e38fc628424adc62111be084247dca4711f51fae20b87ea929719044d5472b9736053c4f4439d85da0e7222fc45f13e50e2614c83888b2f1cac2cb820e8e73252c620873880472e445c984f9004524c65cd830c905720ac1248b92922f3cb45018f2e91872e744c188c286e30dc443d8da291a31ca4038437186e234dc11f45bf968616fa410cb911b6a12bc48146c98e962a62063c9f9018d161627784f5174d0bd646885aa85bb017424f405993a62e62011cb9105ba0bd402c802288b7116c41044418a7e110429545818b0216144e48eda883f1f3420f46178caa2984364437d90ee18c459b861684071d341e340ef92d2259c101837d01dd243e1738a3d0f1d071e0e387a08c0b23ec4b585d10c09240e6df8a9291eb247c50b82108df701fc041808b0fca1bea2d2cb9706d629242d242398472)) (q (ReplayFast.packedGroup 6 0x7e436f80eb0682152c36c82dd045a0aaa25dcb9b00960e145c986f1172a059427c84a901d209145cb44a9871e134224cc7250119122624c848907722e5a24cc6f1172912260258b9b149d110626b84f309a10e165cc8b9b09f20f02192c56d091109be35c826e80972e6c02585b0856b11a455941b3811a2352025c04b172d05a63e388cf04a60c92046ceb9172a3b34216868080971e745c9850d00962e6c18b8b95165a1f4431081b30e0e0c4455f85e1011a1c6c18789df02d212ac21f849b070a04ac1768441127d06ce3c48b9880972e5c7188b9308ba38146d188650b2e15e45cd879d00962d9c1868eb90662053c53d8f7f17323ebc79f8f911e3a14340d98fd7062e2e54766842d0b0e3c241a98d37047e169c0a88a99136a2a44792858f11ce17741c08d2305690e0643b866b0202264445b8626856b15ec41884a91d823e7c7d08765108e12ec2e28f1111520b2c15a4245913619e41be847512a506ce5cd814f0f3a012c53d8b99061a23645c9889b16521f4457f89d500462bcc18b830f0cee1a0c5ca80e9063e0c8408c89891386254c34a803f0c36150a025c24f172e38c45c9845d1c0a368c43285970af23ae41988f911736053c3b0879d0fa23ebc53d8b990b82169c0a88a99016a012c7eb8f0906a606cc6db841f14de20c476088e9048a126479f83170ff109167848e311b4621943ce87d10b82169c0a88a991d721d845c98b9b029e29ec5cc804b036636dc20f8a6f106223a4760845d1c0a165c2bc8331016a0d4c7eb8faf1f2213e42688317071e03a45ca88470ace3cfc2ae41b38a1a1f442d188b70bc20912025cb9b029e29ec5cc8b93152a012c3ce850d1136236459687d100461144525872b06ca27545ca84e701d20c7c1dc83810b261a1c1b2856500462e6446c8af716762d044f384d30cee105c2a58403166210ac4e184f10b9e06cc54d84b08d0f1fec341875514ea29dc40580a10d2a0b9c382865d8ce2131a1c0c5650f3a2e6c22880231726143444d8b9911b22cb427c87d10d1e2a7433183810452049445a830b05da19742b4821101421a5451e829c8acf1f44343856713961f241a4835685bb087c17182dc872710fc1c947f9908e15723dbc8410c7204023cecb9d06ca2e6c5ce84510aca091a01cca370071150e5398543041d1b9e76088468acf2d8c2b345c18b82098232dc5f30f41193646b83cc8c530e743cc45c59e3a1714792865b11e61b222f7c3c5122e17ba177cf1d1e4a163c7c88f7f11ce15741778a868bbb3dfc6a48d4711b603ac2ee42ef9efe2e6404e839d0c1a0bba20dca070c8a106a2f7c7ad0a0d177636f895d05df1e6417743279d9a2e5459583268b3f383c2bd81b514dd16461b28369097d14364c9861e83933b0c76b81c889d7045c2eb44699c3a20ac70d439d8122024c17d409d802e006404e41fd9736053c0fe435f8f5e219a193c42d152107f65cd804b0b6102365cd8b290fa2187c46c85e104d2277c21f89a708d2126c1c2812b05da0d7c22082108097012c5cd831680972e5c0258faf17360c9c79f8549172a17cc6db8dbf0ff2169c0a885e91d9a1d845c9889b0b2e381422e8579011a2e743e88fd703fa260c57883111e3a1a0c6d1880d083e29bc707872505820c3475c81010b0626d44248e3110623e4427587891efd07f65cd88d900963ebc1938f3f0a922e542f98db71b7e1fe42d381510bde17a476687611726226c2cb8e0508ba15e40468b9d16521f447eb861f1f22178427c8789061a28441ce8f7f1d7210b4134857f1b46040420f884914de167a09ec5e11421012e5cd83271e7e15245ca85f31b6e36fc3fc85a702a217bc2f48b93113638140468b9d0fa2012c27c830d0f3a0e7469185490b2e11742bc8eb90afe3b345ca842d0b0e1e247bf813d1e3a3e447d78db71b7e1fe43b08fd71e1207f41a98da3083e29bc7078725136a17745488acb1e4a164447386e711720b2c79b8a190e1234dc2d64327972a2e4c0468b9d0fa20c9c5cb413d973a1f444be813c83fb2e5c27c88d9173a0c44383887516521f4425081fd063e0c8423b82270c52083c28684ad024a069c24d84690c991e265cd84f9087e0f02193cb9d16ce0a6c343845714062e6c07484f911b21edc51b847712860c9a046cb9b011a19021cec39d17251b461a585b68acf28ec14943f793760d2a1cec60d101a070c0db8290864b3e7c7d087c7101a2ab436b4291903a2cba0dac701156505ee0748934825321bc44788190a39030e1c789e8814b0dcc2f2408d9736114427c804b14961cac0a78b9509b6139c18f808d172e23645cd84f9049e1cac1c7845101d202945258b9507822cdc2b2836512fe008c56c85ef0bc219dc02c8211088218d4176839d0da2088444d8ad5116902365c9856702520d941fb85f30f1206d40bd85430cc617942c9808d064a0a42052c0c301492b6630f8b9695ab04ac32481e48f233b5c56041b7809604ac3c881b695a316cc78847e39b7e1f8a562c7d117392b0654386c88dbb2cac36e48e99d8223a2483ca6f15a523f618b8b9a91d3184c47e452994d623a2177c59905dd101e5ce856508a214a21a1c3431f5e101a475c87911d5176648385d89573083c31b87be9563227c2fb44859732080424245c1913e17046d1827891770f0c0118b188dbb2a443f886dc85df) (ReplayFast.packedGroup 6 0xd720dbcb9d0dfe13220c0c181036d16d6306895d073a207c2da47239092040211dcb21157a08ea38fc4a905591bfe63084bc88c32e5c59384608de3091c707466b972e1fa433546ed913219ca373c45106e91b160b28a2c8ba317443624631972e18c436646dd866e3dfa316c62d172d074656589bd03a11b5641587588d9b2e5c01182d689cb043c0f384e485e70bcc5cd45bf8b7e2e4a23ac67908e91b1636686c488eb226c23a46c58bd222820a5c27102960662343c68717251abe32c89968d1b3c8404e8a548ab7156c16542ef8052063a02dcb99088e0bbc4aa805b09c2045c29f81eb02b209c439d46878fc2266232cc659172d1a066f8875f1432196441d42f99be215ec6fc8db51722368c20f82f88cb311a445f88a882af055c00889ac8c9b37c44f88a6b15961cd440f87408c030c345cd45dd8e4a1f9c15b413d964e04f22e7cb91084e17bc56685328b9318dc23b41c983923c42189c42b062517162f088ba8b83236455f88ec87bb1c9440f8725056e1cd45448a6a83a337c46da8b91159607441ee45bd9be227c44068a6b137a26ea2d0c33904c5166e1cf858509a1165e7c8859c86ef2a0c1bb458f972217ac57342f99c0a383c5c9899705f220a22bdc549128915e65ce8b43130612f22bbcf09011906ee5ca8a61037515c61c282b283c302bc394820f04ae01ca0e4c1c903c115b644a851c8acf094c110455d8f8e233c0b48ba9112a0dba2adc7990de9155e69180b08a8b1d8448145439e420e7452a415d8ec20572286c3750d2912b67c284ac8097012c3c48b9889af3b345ca842d0b0d099e75c8266899716f47d244bb9172166a256c8b91f3112867938f38892f3c942c744899e4a3ce2229c5970af1002e0058578888b15c42bc44318b2e15da20cc00b0aed10367eb85a086b73f5c1ad43859fae10c21c0cfd90b410df67ec8430869f003c5464269812209a2192c6230f6d021e043872c862713d419242f3829e29ea148c29117250bbe3cd8b9885af26a45cb42af862e2e6a155c00f08310a9e3c98b9084ef27944fc41ed83da0d3a0efc44503bd06fe04081be84df1b74193424784f215ea122c073041d012e0258b9a82bb057454941fd86a616320f0ceb90dcd06ee39186ec82e721bc0f0404b8b620c5c0258b951726091c5cb826f14c2226c32a8b370f8a13e4228814f11b20c3425480e9048a07f435f82a70376053c5c9889b0f8a012c382817314f6131a0ddc2fd05561b541488575168e2cf409588b505da13f40dd831307f223aa137cb9d1686230a123c31717261f140258b950caa226c5cb8b370ca209dc33c88450d1207f418682471686178451189750e3e114437f89990202237c38d84ab0935091e0748b9d08a22e5c46c8b371726226c3e2804b029e2754123870504dd091e5ca8a611726195444d8b970d8a0a9c3e282ab0aea0bf44b88987048d0a9e07382a685572e4c32a8b9514c21a0c14e82fd054f1bbc34a4277972e2cdc44d804b0caa2984125892506de07f434e869f0d460df44e882db0c9909be5c986550e22206c0b982d7098e0abc3204269813224ba133cec1108e3c42081c68d1136190a059c9f114d5012e5cd80b3009610fc5cc8451173a115c13488d9172d012e5cd80b308a6012c13b8b9b009602cc22a843f173209bc081826703fa03e42f2889b0cb202bc0f4807084ef2e4c300832084df0d9c2f241039736012c0598b97062e2e542288b9d061a10fc5cc81031092040445b889b11b202bc3e8845302ca152c26183210c0209bc57887e90ce60a742a288bd034606c2137cb9b009602cc229843f173211445ce8b290fa22e5c081884908aa0404057854b0bca130c190826703fa09d407c84f908ae277c3d5807703d206c448687f700e201cc0d681f90a2213544dc82e3092d040e0598b9b087e2e64025826703fa11445ce8b970a1a226c18b8b9501f21f44594845308ae1284265859113220a9c5cd80b308a22e745cb87d10942264422b843f17322ca408185910996368c43282671a4609e42d3850d08ba012c18b8b9511b23c241868f3f015e03e43b08fd708a6295c2a5829301d20c847d786011c0a05441378db710da21bc51e827706510a9e1538843147a1af404788050aae1fa44d783c9044a13f432b803f09860f8c0a442a7973602cc2288b9d172e1f442508991087e368c43282671a4609e42d3850d08ba040c02583171e120c3479f80f90ec23f5c229886d1b6e3ebc20f8a6f138a0c843008e0504dd09de55b893684df3b345ca842d10ca165c13c85a70aee3ae42bf858706a63e447bf8f1d083e29bc7078725011a3c94177858f1dae239c76085dd159634dc2d64267973602cc2288b9d172e14340258317172a10fc5cc88d9061a09d407c8b2908ae21dc3358631148e0df44d9838104ee261413381190dfe1dbc23e85c912ca1aba133c4d5034e12b2081cb9b016611445ce87d116ce115c1798b9681672e6c025816509f20a9c155826f1736103402582670166042408142ab84de25dc025426f9736012c0b2826f06c60d9c19085e5024a2a32137cb9b00961224057816509f2164c2688321063e139c26d82ab0ada156c394826e85572e6c27c804b02ca0c7c1908385172612ec0fe889b172e02bc3788b95095203e40748275150a1ca430e820f00e601dc038827b0cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc1cd8d230af61f7c0a8841f1a6e15c45ca842d1d9a3ae4005857f0b0e3e0478e8f09172e3e4418887251e5e1d7c1c8855b030a2a2447d8acb0f5e211a1cdca4709d50c465ca842d1d723b341cd4269972e02441c8809705222e6c0ac81cf09c210fc23b8b9500962e441e7813d1e3a2e745968f09126210b475c88c311323b3422e8db51a6e231423a85f30dd21f6479f8d230fc221441348da3048e0c441cdc57f0e4a161c04683530f8509a643a82950ed209a2148c1cf027a2e745cb8b2d11861f145ca804b17221c1c4988b9d172a012c5c888c3116e19ac6918db5172e2cb40dd8da3083e02441c88097045610643ef857b07363cfc5cd8159039e138421f8477027a3c7478487c5085a3ae47c888991d9a117469b82470afe161c18887250a1e1d9c5658291173616c2148ce05004e1a0c14885ad08de15d41f586ca8e0f0b9c23ccb9b087e056449884e101d22e541e7870b11b20c8423b892b015e09d444c85f310e61404176870702ae1cd4013803f133611bc23c86950a96065454083690b22277c42e8883038d1c1e55f82950ee21a5233acb97173a258c4c0850b14120fe21f5c2e311050c4637885b11c09073e0258db512622e745ca8b9111862e6445b866b1a4610643ef857b07363cfc7bf813d1e3a3c245cb842d1d723e44766845d1a6e073c1888b9b0b610c4670281510afe161c02c8da3083e15c439289b5011a125c40c80950e7e1ebc2d68acb07d501665cc88d912020c4455f862114ea187c02c41cf9a6e012c6da8931173a2e545c888c3173222dc3358d2308321f7c1cd8f3f1efe04f478e8b97165a3c242168eb91f223b3422e8091012e0e440e78b9b0b61073e70281510de215fc3928587011a143c49c86f50ece0b2c56582b913e216b46d181bb8e0e21d4134413d973a2e5c59688c3172a09d44c182f703762e5c3ac885f039e21745ce8983165a02bc0258b91116e236409e87d50be219d43fd847e83772e641e780e903751a8e01f85a48c5f1a8c48743eb8ece1dbc2ad439b92622e5c46c8275172a02bc484839b146e18bc173893507d622823b7c76f0a1d1fee01f82db0b491f2e3b3850f972a10b449c808d0dea1fea1cac67b10be1d62086c5f3114a1f2c40e8395021a1924341850f16822252466c031115919a65cb804b172217cc057862f166219a426c48c397262e6c2d848bb8eca14a440241b383660ae202cc5e100b2084245cc2e9093d1f0e37a82cb0f85159e36b8566916b20a404984889143021435286088de73c2454886f3172d12867848b970b72128416584a512221fda40dc83702391bce0448a5510360ae422786f2828f2e443bf8221028e098a44acb3b0dad21b632a8b430df120661c8880d1031156e76689b51e122e5c19387670ab52136165895d05711f0e7c887c2909338144a7468d9a46219a244cf1d1e122e5c37a84890d1a1e62423cd230b59210e3e38f910eb920ee441826290632e443af88a90722141c00c85eb04c60a54415c12b0f2d156e2ad839d103520a678488e90ece150e7848b970dea12242a183908e672b7c39c40519732138408b80510e651bc62bd8db51722214437842478d92091c380872115651f0e5cc8f81066e0ae2378c6f10f86253a17acdb515be0bd404b86fe8ae315c4390894e8e6b2e6c270873514390f6e5ca8909172e236451b88a514ba17cc1ed82e70f921e2c22884a8867f13dc19f424d97262294126455b81123c7440d82b9013a156a40dcf1d1582125c15c82cb09123c2452c48198dea201616582b991ce0ae23b7c75f0e81167e56d8aa1094106d642881b48ae334dc11f859e836b34dc53581b50edd01067848041172d0ae64df84bb0ae10aa6474835311ce166420682a9070a1edc15c89be8ff70b2c52a87fa8cd707cc33545718f6e0d6c2b847fb9e4220f420087f68ff31edc1c247f7858e167420682b3070a1b763db87c70dba1d72265cfa30dba132a3f6c2cb0fcf26fc3db40418dea1224340804088331f7c20c47e3853e10623f0c5ab08311f7e2a285aa8fb31f342d54739920e2aac39c85ec86f7260c1bd86f88a531bd42448f2d1e5e1d7c7908a0d151214a452a42b985961bd4244868105710de67038b9306f2114a3e8cb95085a162a264cecd172a299c264458d8de2265a044c58d12e602223cdc99714bd0e3641c8a090b29072676681c8838f071c1c642b985722b4479044c9885a2b021a7c42d0f35054e3ec84c880eb0d9c0f48074802b00540a9834e8a8b15242a2857a8f9b1ba40c987e28f8f3ea43f6435b9f4e0d6a3dbcfa70fd9184e7c38f948a333b0c30943819f5e0e02206cfaf08190e0e7d78382892f146424b40898112125a1a9c353092d162e28c858a8f3b02242c5458d81121632123c24713891b2653789c48b6716cc364479b950e3c4a2cdc59b17351bfe46686fe827b04f45ce444188822e6a3b7c7df05e9021e045808683e307c454745bb82ba36dc42885bb0ede2e423c9c2c109ad1e460e684d68edf1d8456945b59be2236c40f884c89c71eb427140b3816616d2264c4c90421076e6e48dcb03aa076a3accb9d165a1f2c2bc415d82ba15ea08fc01d0032047c208412588aa04940f38b1686270a5c18947558e3a2c4239dcec10f211bfe5c88db70dfd1cd6270847903211cb652b88728dff1d843e644c98e32) (q (ReplayFast.packedGroup 6 0x109a039c5fb1e122e5c78e87671582125c09e8a5505963c8425084010fee28a441e8f2d1e5e28642f78dcb083501961b38473139a1792003c00701d1015e139800d11a201dc047887a800f0d940038057172202a422d856080af0194003868f15e62d0c6268b9b113212d449084510c860a0c04f8c4d15e60194003868f1132190c25a828312422bdc5cd8ae915f22e5c46c8057157a2914538899d08c226042fe819080af015c00388fd172a01945cb868f189a2bcc25a807302ee1a842f9889910c22bdc5cd860101521d34321892115d22be45a08b3b168615d407a88d9172a081c566895912d22adc442870b05da1a544ce888b0766179401f82d50abe023c22d85ff0e5e0a2c20440f587f20ca40d78460813f2e64270892b08ee198c1f7810b12f612344aa4073989a0194003868f15e6226443088fd172a2be4558836f0682023c327865713f5015e00388fd172a01945cb88d9189a1a3c579889910c22bdc5cd84510c02248425a8ae915f22d0459d8575069221e430f83570c72021c51f82ed00ae0fe455b86950f9e134c20e8aa71461015e03288fd172a2bdc5798b9b189a001c3478b9715f228fc25a887906920d5c46c85f308a224845748461130217f40de8477065206a43c5400791fa2e545cb83b9000d010e46c83d30e3a087c4b581fa800f2e6c5748343172e236457b804300ae23f45ca896915e6164457c8b41167615d42288593061a001c5cb88d915d22bdc57c841713ce28fa003c403085619042d8889b135614c42ac89e70cee134c29d8a4507f2270c07780070c92161425887810639015e47e8b9512ce2bcc5748af70b222be45a08b3b071e2af44918b9b06ae26042c98007111e270c3958b910e2e1eb4131875104ea0e0a021caf315d22d0c57b8591172e0d6413f834315f22d0459d857504820e3c55b8b9b08a2164c3958b9100ae17e452383f90a960a042018007131a10ac3858321063e0e0c02184fb041e127c0248077054a009202bc065068615d45a18b3b15f22bdc5748af311fa0d642c88241071e2e6c3958b9111320c342c98451172e236413f8b95189a11844c087ab100e24d421d86a51142037420a80730d4a0e3c3958b9111322e6c2288abd00ae00a41c1892113ca027c07a88690fe60a2431d863f0ac6103c219888d050e221404a80cd08720834507812b07b213143ca40738a6e063c49089e502aa056c08c8117013e03d44348a150a2a1fcc34582890002021c31f820f14e60bb42198073050e22b4066888308710e0e5cd8451095219042ac858484832e5c46c8383172e23644ce8b9b148e17e4228859308060c3421586950c820c7c01f89ab0ab21ff4303830f0c6e24a41208057073d0e0e3d58807126e0f94352894886b30d0c0328af70aea2afc5cd8b9711b20c341ac8065172e12dc47e8b9515e62ba457b8b41167631342ba896712d20d5c077894d111e21a432089ab061e19dc3ab89c30dae14721acc6950c8226ac18787750eb61ea21a1cb9b173215d44a542c38a7e29920afcf1d107a0d4434086d080cb02bc1a188fd172a0b0c2ba81eb17362bcc5748af70b22273c29d84510ab223f45ca859300ca0e3c55e8ab702b21cac1ba84a917221614003832906ae1cb2032cb9b02b22e6c5cb8ae9061a2be44af88d915ee279c57985910cee26242018a470a960c3c08c84d30b26114413988fd172a15d444d835917361ecc0f589cf0a7611442ac87a313d21ae40af80650bca127c1d381ee86b32e442f98b3113861e2c34a898d093e00fc466434392be2e62161c3b9172d059e30987c70996059a134cb950be62e4c125868914c2227c134868711e908265cd8a4b172e2e541dc8365080e0824027429184fe00f4161428d87720a3213ec86f0ad909d620a8280847308e438e405584c62b3402a4269972a176451f8b9884a3299c5608a2f0b65077e2c587f10f39075e13e8a0a839f0b1c0e741678706059a0e7c7b70eba0e0c7d1816786860aca0abc6f50b320b2c20689bf0ff20aca09ec7671e3a22d2099c1331595019e1ac8b9680b32e441c88507146501562f787170a6617ac1c8404d83be059a005c00b17360c5a005c00b12be2e6c4f0804b173605644618b911132002c2288b9717322cdc46c804d0e2e1c145ca85f300aa1f1457b86730279015633b84d506ea263a026cb9b149e012c5c889311736230c0ac8b9717322cdc00583db0aca0d9446c8451015e09d444c8b95004618c402c866901d20c7c19082e71626094402a8415082e26242a883e313360e3c2548375117a013427a850103ae0ef202acb9b0b2617cc20184d908561c2c3c5898d06ea11dc24f869509ce019c01f859b00aa035a005c8c3172a2e6c0ac804b172222640058157079e05fe5c88717054e17cc23687b1068d055e5ca8931085a3b3475c804b1b6a2e44005872111860a9c6d1886512061f842d58b9d173222dc3358d23083e1b242bf85870eca3dfc7848b97045a3e4422e8d37072a0ee478e8f3f027a38142b88725136a02342ad849715960ae42d682cb0e12286437a413d8b622e6a005cb9b039e10fc0ac893109c203a409e804b17222e541e7826905ce1c2c148832108ee24ac19b8b97173a230c13a889908ba36d42f983b90a023cfc17681571c0a002c5c8874307160a5411087730ee205fa005cda3004e) (ReplayFast.packedGroup 6 0x1f84160830d1e1200f65cc83371f023e4475c80b51272239c2cc840d05660e143db89bf05961bd418b808c803f3ae47668f1d1e1202341a988e70b32103415983850f6e26fc16586f50d5e04f2004c01f008a2e6c5a0800914822cec5228839148e17e42168207000e2d0c78e8c4d0aea2e6419b8f811b463cfc7188f910f1236d402e89e508e62a742018429098a00c401e809b0ebe09d4784409b88522e6421f83371f023e441008f09093e0e6413a405d8a92368c13c85a717321e246da841f0d9210c454c82c109c2045c142843f066e3e0413f84ed08ee065c75c84f709ea02d47668139136a162c4738599081a0acc1c287b7137e0b2c37a8a911e1100c621f827f0062181c10088b90c6d011600f827f1682002459d8a45173622640038c4d164e06fc25f845714ee01147bf8a7d022e138454085a3123e202c26e84b50ea6274c327819709f60dbc0bb81ab06ae17d2022c007164e12fc53b8c4d0012007c6d18b4114822cec5228839040e2e6c5a18f9100ba001c59384bf14ee115c62681bf0012152400f8da304f2169c5a08a41148a081c79f8b9b1c622d0c78e8f910aea012c27c814f1be211dc0e6874b09d22a6475c80b50b46247c26e81f50c9e26c47978f091272239c022808d0dea0b2c4df859d081a0acc1c2855d0f6d01766da841f0a92368c13c85a70d9210c47188a99058206fc5208a451e7e3c742d1891f09ba07d4327861f136237c47978f090e72160449c88e700ba0c3475c405d9e123cfc78e88e90dea0b2c4df859d081a0acc1c2855d0f6d01161758429067e1f0418c894711ca017200fcb410012290459d8a45173622640038c4d11921d0c438894d06720d5c5668abb0462007c2c481bf1015007e5668b990956007c2f98632803f10fc24d812b0cb500265cd889916822cec62680091192190c3a1887d10e20d5c0c885f3003e232c469880b0e3201143c48b98808b0a9c31988110ace25340e0877e803f2e6418681a28013001c6268009037e007c31c820b000e313400481bf003e18e41138751164e23644038da310ca10b41038f3f173622647188b431e3a3e4413c85a701362f2c34784b50be6193c30f86bd0d8e37c41a08a5702ee07343a58a99008a047405c80e50dbe044c4ae879914a63dfc05686df0e3a1182056c1711d7202d405682d91c0a1acc4cb85fb0b16239c2cc840d05660e143db89bf05961bd45488f088137001c6268009037e007c31c874f164e12fc53b88d9100e2e6c5a18b411676252448f854f01c607fc0048b27000e12fc00f874f189a06fc31c8a77123e153c46c8807129209fc44c803f0c12169446e87ab013606a40d785f6813718e401f82270ea22c9c46c8b9b01360e3c2ff85e481372d0c59d874f01362e6c3a8803f022603cc04a81a705760a1a079c63901e62264110812d06dd07fe07489348383295c11741a39192226432186850be61d0c38687d50e321e2440883090ed60cca0d0c7890af506460038c4d0b1206fc48f40ad815a198c12b82e90f3d05c613f8170823b09fc069852d0db5044e27081128137024c04d811d050d038e46c8807129209fc4b2896712d6315c4e180e3066629c414385a5023b1d542ed40e38e2e259c53c8abd14fe03bc271401f8012001c59384bf14ee31340df880a801309fc1038b9b1132001c5a18c4d0aea2e6421f811709c20a14120831b153a00246d18865189a2264120831b04f2169c2188207153a2e6c5cc84e1066e3e0479f8e31000e2d0c78e8f910aea20dc4698485003e1d7c03e8f0914a2252475c833101c6053c2398db50b52107c26b86c912722a64473808d0b321bd416589bf06b60acc3db838481c708ac2708117087e09fc44c87bf032e27f4123802708ed0026004831b10d209fc2168e311e3a11cc071809b012a25941c8811d00fa06444cd80e8832300c406e802b07c50476002814f1b6a2e6421f83371f02368c7188f9113b608043658f0907620cfc403894904e9038e6d1814f1b6a107c43282790b4e2e6421f83371f023cfc78e8f9101c6053c6da847317320cdc7c08da31e3a007c3af807d0b5229444a482751e11038e4ed82011e120ec419f8807072e047476689490fe6165475c8df10d921ce43c88a9911d20d4c09e88e7059616644df835b05661edc1c24009832e064427c81a10382068c24d800901c50646626889910d209fc5cc84ed022e2e6c2708191007e0ccc0ff88611732045c5cd84e104fe06440cb84ed087e11dc27d85f30d0a203c28d87d50f6a083213acf3f1d72219413c85a70862107c364857f153202d476689b50b16239c2cc808d0dea0b2c4df835b05661edc1c2424790120e8c477826284832e6c5cc84e1022e10fc3a889d3048220dc01382d4848309fc5cd8b9909c2045c3a881971686081c142843f13a613d409c84f71d9a13b475c87891b6a06443a683371f02368c2168f3f1c62001c78e8f911a6e08fc3ec8adf0fc20cc42c38241007e0ccc6268679041612d429187d503fe0832120cd23048e2a644da858b11ce166420682b3070a1edc4df82cb0dea2a44784420d86ae2652103c3b9172d07ee0258db4837b0b8c1c384a71075056e21f87970fa61e32085c03d0c0e0a4207ac32711d20c1c75c409f854e0b9c3a188990be6247c31988cb0a2e1c342b3877f02520fe202ac5ef00aa))) (q (q (ReplayFast.packedGroup 6 0x2e5c5cc83371f0215245cd8207168616c4702830d062e3cfc71880071f221e240d08db5054e169c52187e111522a643c9803d003e212c39e40739b4609e42d38a4308622a643c989b5011a125c47385991e12023413c83371e3a1e2400f840d1b6a0acc20f8385129e1edc38989bf14362352000cb970d121a145cd8207061a15245a185b11c0a09fc21683171d9a03a479f8e31000e3c747c88c4d11b201cc20b80011e120fcc0df805d0fd218e46d18719116e07dc22182791be222a42d386b3039a1d2c54c80d1132e0be44de811c80e72c9c5cd8207061a236434286890bc219e469185490d1e2d0c2d88e0504fe10b475c83171d9a0c7c0748f3f1c62001c78e8f9101e61d0c04b805d157e0b940a98af10a2e01cc4608df1088a096c1988881153234dc0ae86b3132e04b401b86070ffa179431b80291e12066c06884e10cee0e42096cb9b061a03cc342868900ba01fc784411d85ce11f2079c6891736081c18686791a4615243478b430b6238142168eb9062e3b3479f8e31000e3c747c88da304f2169c2188a4306622a640798a1b023a1fa469b88b703ee37c455986b3016217b478480d0823b15d45a18f1d000e22645cd8207062e0c3433c8b271c6216c469182790a92169c5218a9908621e4c3448c4d0d0a137442c8d3716762d045b080ad1d9a3ae44da8e05085a3cfc50d80d30b1629047848a1b1d72152413c85a708620cc42168ecd1f22023406886f505961004075821f12ba00142cc840d05660e143db89bf1efe10fc3c481bd1b6a1eb41af40f384fe0c7c01b86070ffa179431b802914d903ae46d881f0b1901763a18007189a17840df8152807b3ae4718857b1b6a1f8419885ab095e081c79f8b9b000e2d0c78e805d0d922a6401e40e384fe00dc17787fc81a33ae42c387ca813f2afc52083f906722b3431982310f422a9c2d740978dc617cc6a48d4701d6236c5cd889916822cec6268743010626dc19c8acd052a1e8409587170f2e1ebc5cc8aa312de0f42041cb6110fa232203fcaf1008a2afc46c84b717362d0459d80e9062e0b9403f80970dc626dc19c8acd12d208c40d28aa5044101fe2168b9b040e0c5c7668eb91c622bc402285c11a4615245718aef01d201cc6f8825b08620cc42c388d905ca294c3cc8f3f008634dc0ae40438a9237c412d83171d9a3ae4718800716863c747c8874b1532143c3b389971be2010a039c589096e22645a08b3b009606ec04f8a2480871acc2d88e04805f368c2d88adf109100061038af10aa2105c4c08b3b16822d0c5cd8b2716c202b4577841311b210b479f8e31000e3e442ba80e90bfa00bc074841715e226042098b9b029e000455f82a712c100062168b9b040e2d0c18b8ecd08263ae4718814f1b6a2c9c5788471082e260407489e501c61a9469184190662161c3ef857b11b2201c5e5827f007e037459d8b4116c202b42f98f091e7e22640038f1d1f2231346d1841f0d922a6403f804308ba1fcc435891f000218dc1d18e050ae2265c3b3850f0bde01543708128808737c4039402f862e16c4702802f11b22afc4b080d105e60a9a017cda310ca010c6d188650b62381418b8ecd07c60f9c2098eb9009613e43c48df109a23dfc12d84310662161c0178da304f100be52186b3153200ba021cdb51206169c3f08a4315321e4c021841f129d010e18b8ecd07c60f9c13f8f0908263ae42058415082e3c74021843f1efe00ba021c47709de13d412a89970ece143c796875f03ae00dc021402f803e3e7c3a0848b005d01fe03f80830e3222dc14488110c7e0334219828680e7104c75c886504f2169c21883310e962a6405a8f3f029e36d418b841f1d9a1ce469b807281c7236420b841306662bbc5788b610be622645a08b3b126a259c17381f70e2e1eb440882b10f42053c254893d08aa021c54b85e481a72e6c02288d901a625a455b830d01d224da069cb9b0012011446c8ae3100e11843d5898101e60c7c5cd8009008a2364571880708c21eac4c0812d15de2d8421780a9113209fc34785f311b22d0c5a08b3b189a03a418b830d07de0fd40718a570b6217f431b832909a213e408e808f06de1cbc36786e1138610ec069411d8cae08e41dd40e38be61a3c1fa8ab101c6094c38e40f3825a17cc46c8b6111322d0459d830d01d203cc13f88a1126a259c07782e7023a1c5c3d688410f4104b646c8aef15c613ec074831f0bfa04b4054842f0b9104b627d8b6106422b340748ae311b22bbc2fe812d09b203cc5b0831f06420c340748acd0be6236444c86c10d7e211434b8801023a259c49b843b0c0e02e2096c36708e623fc268411d91b22d0459d83290ada09fc3d688a1138624d2079c1af0d3a0ca437080da81c71a3c1f78ac90d7902e647f863706e901160048ae316c22d0459d80ad17362e6400482071c6202e4022878900b902e65cc83371f0210b479f800716863e446d182f310ca0abc6da8ecd12061f841868eb90662161c05c88651206169c20f86c881732a6400f841f129e38142d840ad9072026c4b38a411b92372c3dd872114ae140c2b388d306d5026e4ff8a010b29017644c87431b6a2d845a08b3b0be622cc3198d23136e34dc4284045973238c41798db50af616ac3648a9911322d0c5cc8b410e860bcc5b08b9b054e20c46da82071e7e001c78e85ab0d92) (ReplayFast.packedGroup 6 0xc7404783b518120eda015cb9700562c9c5cd84e10002056421f847709ea13bc5c883cf00160a145a185b11c0a0c5c76680211e7e37c46da829f0fc62264498842d1d723c240038f1d1f2231340768d370be605fc23c86e9005e25ac173874b0d661c941c884750afe04cc068402b973613840008159087e11dc27a84ef050a2d0c2d88e0506420c7c0578a85062e2e440108f3f113224c47848b97000e3c745cd84e10016045c5c883cf087e37c46da829f0fc6056469b85f302fe1ba43a586b3005e0c447968f2f10460f5c0058df11b6a1f8c5c88b9b02b209cc12a859b0622014c1c8802b032d00c65c884b70e861682017cb9102b2387440f89bd0ffe0c542368437068d00ae3a1838a80430ee45cb401d8d8a0c0a004cecd01a100060008b91003a00243c48f7f17363cfc718804b1be236dc14f82610e962a640e6800716863c747c88f09049e3ae421680b5062e16c47668e050d6600f4021401d87722e5a004cb9b004200047188d37189a00740038b431f222e646db8b91009637c43f1829f0f9a1d2c54c8b97062e1e4c7848f3f039a3c7418685c1085a348c0048019003600f438485ba80130024074402180022e4421f84f9078100765b3810280133b3421687e31d720cc42c3829f17323dfc46c82e50a8a1e643a589391532239c04680d280032e6c103830d085a3ae418b8ecd1e7e2264718800716863c747c88b41167631342d88e05000200846d18865172e3c240308331003a00fc01b802b001201145b08ae300fe02b404b8a9901d63dfc3c4802f16762d045a18b9b040e0c3400e8037172e313444c800100560024571804516c202b40108da310ca3e440038e311e7e0c5c2d88e051d720184198807f012e2a640758f7f0f12138408b8285087e3c2413f842d1d9a3c743a889d308b2065c27a813901a2037c4cb8e1d14a61ffc2c7402f865a00bc01880d101be265a018c7990bde01542f5896b02ee1422017c43f0aea387440f8a5313ea1ffc10085eb05c6017c24f402b95e2264c4c88896803b2e5c010800117362264626802f023600bc00e8b9b040e0c3475c8e31168616c470280211b4621940308331189a2264000827f062e3cfc0038f9100fe025c54c80eb1efe045c2708113031e01944f28753065a2bc4039831f0c6e01dc26289e5087e09fc5a185750062037420b83e3130200ac21b80f282372e64022811315e21d4a079c1bd02b503ae78e8ecd1d7226d421685871e12023424b8b9711ce034c39f80df0087007c4ae875f103e010a06fc2790d66253c6f881fb083d034e3cc860d02ad025e13c8a4280ff219413c85a680c3114c218845d1be2096a017c0211b4621945cd8207168616c4186842d062e3cfc71880071f221c4c0308713003a00846d18865113200045cd8207168616c4702827f063e0c3418b8f3f1c62001c7c889e5029e2f8431b832d1b6a01dc48185ab14861f8454c879300fe2e6c0a78db50e2600846d1886512061f847188207168616c42d58a4315320c5c3c982c1063e18dc03b8001189a22643a98af113ca0cb45f0801d04fe0c342168f3f000e3e44017803d022e063c014807301b901fe5cc8f81066e045c00f818f0d6600a46f8887701b901860898061098614dc0e18db5120616ac0178a430fc22a64160879300790186389801d172e00846d18865189a22640008b9b040e2d0c2d8827f061a0c8418b80e91e7e38c40038f9102262e647bf80610e26368c4328e05085a38c40848199038636d448185ab14861f8454c82c10f2600f420f894e80c3179412b822700ee164c030807f071e12a429b84f909ea00a40e98db501be240c2d5802f082a290c3f083e915321e4c00f407f97322c9c46c86770c8e00a406e80df0d22262457884b480e71a9c16b406195de29d444b402f8e26368c43289031a6e00ba01ecf7f1732006400b8f09172e3b3478e8060803b3c245cb80211b4621945cd8207168616c413f830d085a0c5c766831f1e7e38c40038f1d1f222f2c054842f07de0fd43318d370c6e04242ff823f0226066426085a714862e647bf843115320b043c9801d002e006438981c31b6a00bc030401d9c622e6c1038b430b6200846d18865047e169c5218a9908620b041148f09172e3814186842d062e3b3479f80071e3a3e442ba803d1a4601cc00e811b0f2901ce16e8a1b01d60342030c01f0eca1d0445489bd0087265c068403d83e6291c3f480d28043313444c800117360c34074808306da21c43bd877d06ae1a545cb40019736081c2d88e05061a10b475c83171d9a3cfc44c8e31168231342a48001045a006445f84530662161c0108743010600f45cd86890d0a0c345cb8f0900fe017201ecb99023e2e5c784883100fe212c410804280432e6c10383171d9a0c342168eb91c622d0c2d88e050a92000445f84530662161c00e801904fe3cfc0038f911b4609e42d38a43153225740108db5009601846f88f7f0d66007a010cb431e3a2e6c10383171d9a0c3475c8e310b6219e469185491b4609e42d38a43153226d42168e05000222fc22983310b0e1c0420f894f132e1d9c5608497000e3cfc0108f91172e3c240688a551e5a3cbc2508a071452191469b8504800315245cd8207168616c4702830d085a3ae418b8ecd1e7e38c40038f1d1f2200045cc8f81066e3c2403980011e12)) (q (ReplayFast.packedGroup 6 0x1144254405b81ae249c02d822105ce00143018537071e0e7c3e4859280b719244484039810e00b40058273015e024c04a80c102ca0d945cb803900b603e446c8317172a17a405d8317172a00e45cb800b00b623641b28273015e07ac060891b052e0a3c0b280910126105c205841505ce046c074839f123a266c29b40bb89b203f405d86c1011e032c49681ef0b861ff401980e9074224cc1ba84f080732e5c18b8b9503d6039c01c828d060500e60738093012200e418640e786ca02bc0f580c10122024c186859305ce174c08d80e704e602bc0f5891b052e0a3c0b2838f157e03cc5cc8ba7088e1102073c69501d1030618b8b9101e2002c416874300b6030406580e704e600b40578093012a24b42e18b9711b2047407486950dce21ca08ec365015e152c0bd40c181e2002c5c8882d10b61d0c02d80c10bce02440498087015e1b040fc83650a9607bc0748317061a17945ca82e7172e1c9c46c843b0bfd03c618b8159023a2e442f38091010e2e5409387a7019a1ee40788817172e114408f80e8824f056408e8b910bce02440498087015e14bc299812b126207b422885e506ea03a4173837303de023c3778695172d047e2868624823b2e442f380910126021c01681eb015e05641b2854b08a2257c2b2804f17322e5c19d802311b2201c4a489c301d224dc49a8375138d03060f580af0df5021e0f58273015e228c44f891b172100b6057802d0126025418b8b950bd20d9404380c10a9603a418686048183030408e8165113e2e4208ec02d062e2e542f48095012619e41d640c184e602bc30589c8805b00b4043c95f173100b65cb800b015e09cc0438b9102ca182c33c81eb12360a5c0748317061a2e542aa8a4711b20d9406085d714b625b40ce81ed0bca01dc0f78ad7043a023c29d8535005a0dbc48e86d30816108c1e5843c823711442ac410384e602bc0f5891b052e0a3c0818ba681830c5c0438b9101d22e5c13981650cf202bc3058b95148e04242f281ef011e0dbc34f849113d1021e0ac80af0e8a227c0f58b9711b20d940438451058a03a418b830d172a2e5c52385f30cf203045cb8a47158e1a9408d40c184420ea433689c90c5a07e4060411b972e0e5c011804e810f0d945cb88d90cf2227c0f58451058a14f401181f704da209c5ca8a470d9a07cc47086a50d3a178410889af126a17dc49d8086820f092436a8b92820b2e64381865c82070e7c079c53b082a08f2076ca47151503ae5ce8069037100d601a8050807b00f45ce40d185b22e4a056c855037e247a01ec0690465003e06880b5106a05ac5ce8011001e23fc056803d00d228d45c9403d801637c469b819304b61ba43a58b9d172236d4218827302d602bc3058b9707723cfc21681e70022003c47f81071f222c9c7848229007a004400788ff03ce04ac58b403d81d6049c5c98e05049a099407f86b31e3a0c3475c857f012e18846d1803d172209cc057860b079e05fc1738478807b2b7c01e40eb8022003c47f8b1681a320d45ca40b583ce004400788ff0c3902b6008800f11fe05ac3ee8a351725025e5ce8b270fd223da039c46308ce0852036cadf10a2368c1a68d2280d300045ca8b9b062d01967cf8fa113e22abc48181d90f79015e009889b00ad017e01b81c3029501763948244807b3dfc01e40539a6e37c439c899710a20116234895680870a9424f403186a2144a015c8a907320122010ca130e1900765cd831309f205940058487015e09cc142843f1382269c03b836708d6137c2c9808f09461e0c185825f153d00065cd8c4d1f222d0c78e800700022e5c7848021003a00ac27384db0016121c7028da310ca01846f8825b05e63dfc092831312623ae4057831706420c7c0d882571a6e0a3c1dc823f14163cfc2c9874b0d6609541f4857f0b061c9449c81b280572e6c00584871c0a368c43280611be2096c1798f7f1732049427c89311d7205641398477074a0c5c190831f0bca115c12b872903c201dc69b829b09be144407c823f1e7e023c00d800514321d2c359895d0afe160c49c82b905961bd40468725056e11a455983d50aad00765cd82f3173223645938125062613e44988159015e09cc00e85c10056002c139818b031a0c8418f85e503621ca403b861b051e085410e840b00d20e7a015c47701d20c8418f85e508ae06c412b872900ee0c3c33b88a309be03e413d8779011e147c1b740219722008479f8001001637c46da829f0fc602bc5cd8899126210b475c8f09172e001c5a18f1d1f2203a418b8321063e16c476687291c0a00ac5cc8f7f0af61d2c359857f0b06010c5cd8b9700562e6446c800101d22e4444c893116822cec22a8015025601146d1803112ce290438640459f222d0c78e80070002002c5cd8b971e1224c42168b9100423cfc18b85b11c0a00ac5cc8f7f1be236d414f8321063e15ec3a586b31d721f8c2bf8729020a107c01e40438bca078412b822700ee137c69b808f00862e645938b91000209cc46f8abf0b820a9c310870f04f601743bc851f10be0dba021cda315be0f7401e808d003222fc1a98529109900f675c85831d9a37c41ee808d06a600bc32c88bb115100be0468ecd01a21bd4326880480572e6c190800100160c7c3948b430b6205645c888990aea10fc27084770056151c44e85531456097c036812b0926) (ReplayFast.packedGroup 6 0x2e4413980350016014454481dd172622640008b9d00d2215c03e81e7002a0874095825d0a4901465cd8051000201bc5cc800f07461792028c03500022e743b08b9116ca2d8442f884f015e215c0378b9900a20ec46e58dc90f6a1eec5c9806901f603fc3c28719172e003c33a88d908f626444c987e9079a03a42f284170cc201dc2e6406f973601bc0f381e90bc901be3b08b91095e2e6c0ac8113007e00d442b8051172e0ec40008b9d1b9637243da87bb109e217c5b08b6508f601bc3b08b91095e056401a892b109e21743df83a3071228ac5ca812b12b501be5c9806901f603fc28587850e3226444c980e90cc10146115806f17362e643b08b91095e09cc00581590f7e014422482990e522272037cb9b172e236403780990002003c01a80af0ec22e4442b8159172e00045ce873f04e6002c6e485e506420c7c0f48077150a085410b884f16c22d940bc810701621694578836900e2023c111852080df00045ce8b27172d018e04d80b1140a20e201ac0351735016e24184810762206a01ac001173a00d43ee8b930b6100d63b08b91095e01bc03180b502b2002c138873f0e2602bc13588a3006a2e645ce81590016112c4f1812b00b607c45cc405b972601a402d852507621c542a94035806a2e4c1d185e4806b2e6408b8b9d02b209c4075805b08ae0ec401a406f80c62e740db8069172616c2031cb9d00c601a45c983a301a21792031c761172212bc0ac8271016a2e745cb898b015e09ac4c183690b260c5c5ca81d50e421c0438983c308ae018c5cb83c30ec22e44257815904e202d45ce898b015e09ac4518369061a3ae479f898318b6264c18b8b951282002c6f8829f0fc61cfc39083911b461c4c2f08f910be2151420f874b0afe16c45c98e0514a61acc392802f173a0f0c2d88a7708ae05644e180ff025627cc2f2807709be023c05689130cbd018e5cc8117057e0f3c14280e900c60b9c11580510a8e076c215806f00f20b72031cb9909c2115c2c9870b0806292423b899b00f220dc031402f972a10b478e8ecd0b0e3ae44da858b001611e47bf8f09005d02d60f381e90bc902c604d838c810f1824499405b8fba01a425e404f828a197a023c0ef0cbd010e2f68997008a02c201ccf09172e1bd432c8528806734dc3e686b30326096c3a58725056e22fc5598d37036900b634a80e8804b19fc1ff400197362e5c0008a4b1729001e5c98655000e05341914007972619540a688ae8003257c0038b910072021c0f580af17320d940008451058a013c01180470442235c012854b061a03a418b836b144e03840cf850102b20dd2012cb99000200e40438007172200cc1b281eb08a20b140278023008e088446b85650be600b413980af062e009420b8039173200040f5836508a20b140278087000e2e440118047062e08844b285f3144e13f4074402592ca0014074898d09fa1e2c024818500860092023c5f3015e00ee598854b130100062288b99000e021c2d88b9311b205645c8871703d60d9416285f3009e1f7400086710a4a05140b18375098d00ce5cc8365006607ac0438039000e2e4402d803b14c217cc05780e906420c7c22882df13ee07dc48f86bd011e07bc0b6820f021229a201dc039005a002c0f58273015e0b6c023808f0c9607bc110800511ae00ec0f5802305bd00ee2b583bf08ca267c3b182431472087401d85e4808f07ac023802305bd011e01c82db14c215ac1df8465008e29840038b910be600e404381eb08a2078c150887f16621be2023c007172217cc04386bd0d7e00b400581eb04e602bc02385f31661011e110800511ae267c3b180d90486039410e821f06d6011c08a83af046d016e53085f317261954228887f0e620fb437c8023009d015e5c98b910e2e0d140b7852e8087267c1d889d90a5500ce228836500662e4c5cc856b077e001c5c885f3010e0b4c01188d90bb20d945308273015e214c42a86650fca0cbc35e87d5016e27743514033800e2e4442a867a800f09cc05781eb12360a5c147816506ca00cc205841502362e9c0218273015e07ac48d828f052e00cc205841506ca046c5d38165000e111c22040078066236413980af03d6246c1478297081610541b2811b09fe105c0b280e900ae00cc0748413082e0d94243808703d6001a02bc91d073e14dc53884510951010e5cc84470881001e55f88d91726114402788c70046001c3ee8105004100ce186836504e602bc0f5891b052e0a3c0b2811b008602bc0748365090e2e4c13981eb123600e40198621157e013c4af8023000e1f7446f80b50bca089c03b81ef0a8208442f08815011e18d436a891480872e642238285051a164c2208ba6806707ac1b2811b015e09cc48d8297051e059402d822d00ae00cc01b804307722782021c59308060e7c081831f01e613cc0e281950212179402e81ef043e0e9c1d584510085015e0f583650236121c5c98273015e246c14b828f02ca00b402b80bb146e0c842f28109074218640ce8a5a8177164c1cf8321063e052202dc0f9015e03a40f58365023613642438b9304e6246c14b828f02ca00e4043802d00b603e405780e906ca13642438b93010e00b401980bb05ce185432486c30db20bc41d081e5025607b42f240bb807e23640f58365023609cc057891b051e059449a8933146e0e3c2c980f309fe)))) (q (q (ReplayFast.packedGroup 6 0x15c20afc1df0fa1056e0058a16828b002c0a2406f972601bc5ce4157801605cc5ce41278016049a0a9c00b0a9a2e720a6c00b0ccd052e12884c880c301841bc4149914a1b943054147913604943118102828b21d4431400185660e14000837c809301245ce401d803a2e72026c04d1739026604c8b9c818303045ce407980f22e7204dc09b173901a60348b9c8107020c5ce414390da2e720a0c37b173904e60008380826f1c8c5ce41338b7e2e72098c687173904be1928b9c825b17645ce4127944a2e72092c20b173904860fb8b9c823f0ee45ce411d8002278208dc4091739045610c8b9c820f237c5ce410391662e7207ec143173903ce3ee8b9c80f701ec5ce40f18b122e72075c5691739039e3f48b9c81cb204c5ce40e18e222e7206dc30f173903663078b9c81af09945ce40cd8aa22e72061c32d173902e653a8b9c816f2bf45ce40b593262e72056cc5b173902964c88b9c8123262c5ce408794ee2e7203fcb61173901c65808b9c80cf2d945ce404f90be02b2011cb930c9202dc29040019736000427c8451172e008c2d88b9311361f74034814f00ce116c5cc8b2708ee013c0528317172a02a40f7808f0e62108403b814f00ce2e6427c830d01862e5c46c845b04fe03a444389890fd601441738a470c3606041f6406b9726192430a852080cf012c0b082c30bc9013e22d85e480931a1c48f402b97262e4444c8c290c3e295c31c8211078e1c645668918800300045cc853f05c21902008c9e50e8613b2000c30d17222e5c2288317172a013c27d88d9164e16c45c987dd00d215940008b931722226438b86710a4a19044d5816f02c6098c263838f13a500061348365172200045cb8451062e2e540278acf159a13ec18f832101d2236459380230b622e4c44c87dd00d200ac008841708e20f8c4c4898108be0e3c05c8abd05ce08844e98935144e019c1fe856907762ea4047842504361c640ba868b0659004678e85b1172638140438da310ca01840008e311d720cc45c8805f172e114418b8ecd172a10b42c38f0900560e4449c804f0aca0d947c88acf159a13ec18f832101d201fc46c8b2700463cfc6da8d3701ae1ba456f82e7101a088452180051532023437a82cb0802166403880110152164c26c898d066a012424a849f144e0614095812f148e0814037813101b61e941f0853900d60f7a038cf09172e3ae431b80b908b2221c2b78f7f1482291469181cf089a15c43cd402b9e3a2e44043800100be2e5c2288317172a013c2b283651f2213ec18f832101d216c45c98e051b4621940308e311d720cc4766842d0b0e01fc46c80231e123cfc6da8091012a1cfc47d89031a46290c54c802f016a34dc3d788670a0a20a41a581c9059616e42db840106a20b1c2ce807105921d7c01587410806073c0548f7f0c6e116205ac96b172213ec46c8b271132105c4c48727126a02e44e985c7019a089c13185e102561c6424a821105da1842027c0e917222e5c2288317172a2c9c01185b1172622643ee806904d20d942f9804f068202c406b82e7016a021c5cb8023028102d628082ed016a1cdc09585650929035e2f98b97164e2e4c44c87dd00d200ec34780d8816b023c2b283b281632e445c987171669013e5ca8b910be621cc598804f05cd027e1018b90810f2e5c5938b910b622e4c03487dd1132000404180d70162190c4f78b6515fe21c45c982a708a22e443a188990be603a406c830d11b20b9455f82e712c2021c110809f0eea02d206ccb930c920dbc090821a816b2aa438d40b181d21a3c2d88b93172222643a18001016a0c3446c836514422bfc06b8b2700461624172891f0be628fc31a803b016102d62d88b9300022e443a187dd164e008c0348845016a2c6206bcb95062d034641e844f02bd03063ee889910c102d653b80b514ea247a05dc1cb0acd02de090836e816b2bfc58483fa8163051c455409997322afc187408785ca1baa03ccb270b8901c62ce816680df1f74034873680bf2e5c18b8b950772278202bc27f029e0e943f740518ade021a00ec01d173500be5ca842d1d9a3ae478e89b5092e15da00ec36913160c5c5ca80af0b2609cc011801d00de262c0118983003a2e6469b8321063e1ca40748369062e0c34057827300163cfc62d8993132200bc4c9899111be0092017cda30df6228c00785e500ee0e8c038821d1726023c03487dd0436014441782590fd20ffc2e3802f00be1c52017cb930fba38145ca85f310ca18e475c800b1be200d46da87e3053e240c3a5857f15be241c2ee80571f220b9c454802e80df2e443158b93009a1f740348b9106420c7c0d8828f052e0594394827300161c8c1e18457024a13e42f2847700ee0e7c1f8837e809b237c31087e8803b05644c58321063e1ca413980af04d6228c0378b0515ea0074190831f0e5209cc057826b114603a41b48993132201345c98051013100765c8828f003901be190831f0e5209cc057826b11460da418b8b950046316c4c9899100de18e40268b9300d21f7401e885f00a21fa42e5807908fd026e5c980250fba04da028c2290e32014204cc02507fe01e601f811280df262c190831f0e5209cc057826b11462e44147862b17261f7400e4051943e179201ac761172200040288a89173601d403785e5001e00d42258b9880df04242f240358ec2) (q (ReplayFast.packedGroup 6 0x1acc54c80c70d0a153c3278731028e2e4c71880071be2152412d8093173206743a58a991c0a1acc21680611d720cc47668587066e3e0479f819f1f22007a0a3cf91028d068e5ca831683432e6c18b419f8bd2092a063cb9701ce024c79f8b9302c238c403482110faa3e4400f8a61104a238c06380ab13860b320cec7890af502ae5c9816100d22984412865511c602aa0a3cb951f022e645cb80931e7e38c419b80a7003d040e5c98b9b1136058403486790fb6040c5c889e50e8e1d245cb8317028e04945ca8097173220fc2ea8a47145a0bfa0cdc19304b61d2c09387cd1a4636dc33c87da80db34dc3e687d90e96177439282b500d9024e02f8b9a80b31224049805883332e4c034822b105603fa020cecd172a3c74784826f06a601040a1408995820222086c11d0219026e08e809a80930474024404f823a013a0a3c11d028d00ee08e803b1739007608e801c809b0474026403d823a00f204cc11d013101b608e806d1739003e08e800e81830474060406f823a01ba04bc11d012d01e608e807880d304740344083823a020a069c11d01a5002608e8008803f047400f4197823a143a0cac11d0941064608e86f2814f0474053418d823a0ae20c5c11d0551062608e87f6815704740554185823a08ec5ce4181823a06da09bc11d026d04ce08e813282630474098417f823a15e2097c11d025d04b608e812c82fb04745084125823a0492090c11d024105ee08e81be82f304742674177823a0d5208dc11d0235045608e8114820304740808b9c820f04740834103823a040a07ec11d01f903ce08e80f281e3047407840eb823a03aa073c11d01cd039608e80e481c3047407040db823a036a06cc11d01b105d608e888881af047406b40cd823a03320b9c11d0785030e08e80c28173047405c40b7823a02da05ac11d0169058608e830082b7047447840ad823a02b2052c11d0149024608e8090810f04740434157823a23e20a9c11d099901fe08e807e80e304740384067823a019a044c089172d04e62cb813882a30b1c2ce86dd000105362da8a8880af180c02b4041885a010209dc4ad0b2e210c00041298b3e2e5a08fcdb70f9a368c08f41278326096c3a58881008a057208ec11d1735047e5c88db70ec21cca028c8d912d619bc5248050821b2e4c0348301104a029a065c1fd12e6125a04dcb93113604ca040cf1d14361bd202ccf1d0a8500c61a9897303f900ae3c48b98804b3c745ca834b069e3c84018400797362e5c5ca80070412047a003c0e9001638c45ca8b97009634dc6da87d9023a02040658a99061a001c78e8ac3158a3cfc5c8889f0be63e442d88b9302ee01a404f8683053a13c41678a63004a187c25e835500fe05f448f802b0c72178c0618221030a1fd2012cb9500962e442f981770016227c5628b9300d20a742788a63013e11747028e311b6a34dc37487e11d720cc47848b97085a029405a8025158a012c5c8815b1a462e4c034889f1a6e36d456f88511b4635240a686b10135009631c815b004a054c02c8d231b4600240b08996819716c40a84081809636d469b87d9001638c40408a990b620542040cb9700962e4444f811d01022b1403f8153148a0a4c4f285268103020418680071e3a3cfc0658b95010225440258b91023a2e5c4f2874d0e9e11640738b9901d618e4113861f0bca0b645c940cb8b622e5452b804b17223e445668acf001638c46da8d370dd21f8475c8331158a227c7848b97085a2e4c03486f70436149435d86b70f0e055c6a48dcb084e049c004408181022e540258b911f222b34567830d000e3c7408e8f3f027616c40058ac5172e02d40258b91014a056c691889f0c72054c7188db51a6e1ba43f08eb906622b0c3ec8b950be63c242168b931c0a290c086806908ba2a64173833502521bc44cb80cb001104ee0408b9500962e447c88acd159e002c7188db51a6e1ba43f0830d1d720cc40038f1d172e04745618ac51e7e1f6444f85f31e1210b459882e7066a16c45c98e05148601a422e861f15320d5425e817d00fe18e40ad8d2302521bc44cb8009122e0f141c880550bde1bdc09d40cb9e5e268c065413b84a609f2094c6e3136e1ebc37b8a05031208d2040c11d0b6205da003cb97023a2b0c003808b010205ca003c04b1722227c5ca8a61172e194408e8ac311e20bdc2f989050c4a13ec0038b9514c22e5c56188f108ae0d540b98174800f05cc094817505ce001c4c683350ae612544f6812b017a098a040cb9514c2012c5c8889f0be62e5c04082d111c62cc409d4129972e2b0c5ca804b172217cc53088f105ee0bf2065c04b1722226479783910bde173c4d2896b0252032c49a41438596050a0bbcac500962e445c980690dd9050e252814282eb2e540258b9715860bdc1738b9113d60cd20b9c04b172216c455a412780162b14718804b1b6a2e44093886b1b4621dc34641718a0a0a8c5c941439f022e647c88337028505be4cb8acb1c6200d4535416b913610920b3c27f0212229a06ac077015203520b1c27f0386123a0a0cecd1d7200bc09e88e70281050e2cc8142828316640a041438fce00020a0c7ed000104e63db8000814f23c453081428027029c00988d08003000409c840c80ab01545c8410d972604345ce40ab80d20502029c54500a500460088b9a80bb02ac02e416184f2) (ReplayFast.packedGroup 6 0x3b3469b802d1b46107c0208f3f1c62381400d8a67004a0c32014cf910311006e5c8841f1be21bfc0a6804480332e4c44d816100d22e54011824b0bd204345cb4017862e2e6a000cb93002234dc718802d1b46219469182790b4e290c54c8e0500c20b0420f8055008216045cd8df10032006c389870914d6101428c8b97005a00dc05483170002044c0aa85e480033dfc5cc809d002e000c5c9809311361a3c79f816100d22e5476684c90046299c3a0810d0112016447382cb097600043db8f91137d0046718802d1b46219413c85a714862a6470280610582107c02a80410b022e6c0498f3f0022000c5cb8f091f22018c0498055005a004401b8f09172e38c46d1886504f2169c5218a991c0a0184160841f008216045cd827f1e7e138408b80e3031e0abc20b841300520c9c133804901ba00c4094815711b2021416583970802028a031cb991efe0c5c18680f504ce00c4094819511ce0b2c1a589bf0b7a04e2008cb971f2200b46d1841f00aa0104718886504f2169c5218a99173600445cc83171d9a2cac5ca80931efe381403082c10b0237c479f830d1d7210b43b380891582239c7848eb91d9a024c79f8e3104ce04a41658189137e1a4c2cb800101661eda008cb9b062e020c5cb8f09082601240418b9b012600b45cb88d902ae38c46d1886504f2169c5218a9908263ae420f805500823c244748b95085a3b343b38a550252381403082c10b0200c479f82cb0802105c270801100ce01fc6f88b9302c201a4074831f0136044c44986371722089c05180cd02a602840318f9102ea171c535819514a60fda055cb9702ae054c54089888147024c79f8e311c0a056c78e8f2101a23e440a8409b82ae2e540498f3f007e10ec1bb896b02fa3c743cc8f91032d020e5cb809301061ad4074809b02ae00b45ca8b9b061a0c7c008806700fe2e4c0b08069014600b46d1841f00aa0104718886504f2169c5218a991d9a2cac5ca8b9b01260c342168eb90ece2b047848a550252381403082c10b02022479f82cb080209fc11380770c1202840ad8f1d1e4203447c88150814718dc55c8113045200fc051815315021e2434a8b9101de226432f40a3816a029409783c881432e540ab80111726058403481530172021c09783c881070d9c0168b9b17260d8c041836901360044033807f02c201a431b8ab90226293401f8b9501d22e5c0ab815315021e2434a8b9101de226432f409b972e2e6c784831700920c32041c16712f22ae2024c0931e7e38c40168da310ca09e42d38a431532381403082c1083e015402085811d7223a40188b951d9a10b43b38a550252050a008c011172d01164dd804502e100465cd805500223c245c9802d02c2055c0bf8f1d00d205cc043818101ce3e440bd84571b46107c0208e0510ca018471882790b4e290c54c82c101263cfc44d86891016168c3a980a301422e4427c847704ee0c5c2488b95134610b479780088023004478440419be200b46d182791c620be43b08738802300b402a8b991736138413f8e051b4621940308e3104f2169c5218a990582024c79f802b087e2e4417c85810082274c00884f71d722e5476683270bf610b43b3808914aa04a40a14041972e2e4c016802b02c2024c7188da310ca09e42d38a431532381403082c100aa0be42c08b99066e3e0420f8f3f1f2201045c9802d00562e4406081611f22024c54e8e311b46219413c85a714862a6470280610582015417c858117322e6c21f8337022e13847c0827f083e3cfc1d880fd01063ae40c58f1d0092026c10989db000602ac0c1404182fe3c740c58eb9060a0102041c413021501565cd8007062d014e5c980490cf500b607d8b9300d205845cb80c7005a2e44078806517360c5c702802d0af6001c6f886b30206348c2a480611c6236d43ef8a4315320b045c98f911722226c0b08743054e020c2578b9700d23c245cd80931e7e039406c8067004619ec029805505f63c74004830c81f72e6c5ca831680cb1a243428096805b2e5c063815717262e6c44d816100d20c5c5ca806501e200b432480fb043604d431080e70a1500b65c98b9b172e031c0988317172a0194078816100d2200c016864f0b96025a016cb9311360584034873113860c3455f8b970ef600b2032cdb717360c345c98b9b09f238c42a4804b1be2096c2a28a4315322e5c18b87911c0a1acc0e680c702622e540b0806902ae3c2444d80931e7e18842168f910f123dfc026810702a6025c22b80b90a9e193c511830b028a3c7400f8fa10e8212e43af8065001105165c98a610ca60432098c15702c201a4344868500f2025c0ba885906ba1bf427c812b020e0e4c38d40c79736051c0638b9917360514186831702621e245c84147972a0c5a098c0071be210b470281031a4615240308e311d720cc476685871f022e645c9889b01263cfc0b0806902621c6421086b11a6e35240cd815d15321acc7c88337003d05165cd831717262e640638747033a15240a28df104b638c43c880c71c6215245c98747028a37c412d8a43153238143598b9917361e245cc83371f223e040498f3f1c622e44098830d003d031e063862103422e52063cb9b03462e6c1868b9b062e2e640ce83371c0a15240308e311d720cc42168b9701ce3e045c98b9b113605840348ecd000e161c6f8825b0e96))) (q (q (ReplayFast.packedGroup 6 0x290c2bf85870d6636d460b8f911e7e006c1908035002a0c5c5ca8001182e17cc190801d0e86000405785931e122e5c18b8b95061a10b47668e051a6e064c0308eb9001637c412d84f90dd2290c2bf85870d6613d42778f3f09f62e4c1398149000a0e2c1c88939003e003c0ab8abf007600442f240159b46005456f82570bba26d45cb8f09004e023441b80cb00720b2c0a18317172a0004186842d1d9a381469b819300c23ae40058df104b6290c2bf85870d6600d42ee89b5011a032c2f98f3f015e2e4c1398149000a01a40c0806700ca01fc1b786bd02d213640c680e901563dfa012cb95085a3b347028d370326018475c8001001637c412d8a430afe161c35980350bba26d404680cb000a2e4c034814310ba060200fcb9902860a1437a8255093100762ef8257001e13945cc401b82c22e4a00cc16117250046139822700ee1f540084017863e17940b684e480230b9c34a89610bf21db2006c7670321002601b82be800f00145c9806902ae025c0438152800b0da40008273172601a40578b97015a007408c800700e202dc0048b9b062e2e540a481170212046c5cc809901b6135455e8ab70ce20c8418f85e500ba004c07c813700ce015c047836f000a02ec10d4009973600045cb801d001200041b48b97062e2e545c8800700e2007405280b5015e09cc5c98069113200440068075002601dc047816b0c72217c398871906de008c07387d50c4e178c08889b908690046000800f0bc9002608b8b98800f001c5cb815b1e3a024479f8001003a029405a8f0906d22e4c0348b9b062e00446d18117022204240798b9900f23e44004800700022e5c5cd8317172a2e4c034801d022e2e6405a8159015e03cc03c890b11b205cc08480ad04e6005c0a4838f030e179445882ad01aa01dc33884170d120144011878e80131794702886500c23ae4000800b1be2096c01a8db51206290c2bf86b317262e4444c822501e62e5421680690026023c0f9806d1a6e1cc469188a915660bd40e88008802300041b48b9717360c5c5ca801d015a2e4c0348011021e058401e8621064217940738013027e05aa008cb97062e01345ca4007861a2e6a000c00117360c5a000cb95172600445cd800102c201a4074830d000e2e440f9801f1726001c5c8889917360c340748b950002058433e801b005a2e4c0088b9b0126089c2f28109063e18dc0038b9101d22e54000838f18a617fc05f80cf00320da407b832b080500665c98899000200440c2816100d206040338019133603bc32f401b8036000433e80111726058403480f70e6211d4317836e803f007c0458097172d007e5c98899002200040b080690c4e18e438c812101fe007c25986ab0d32030a00fc69b0d5a21aa00dc5f3067a193c34e86c680331aa408e807a800f001c5cb401788ae13e423b4007972600445cd814f061a0c7c1908b95000201a40ab88d900320424107822700362e4c0088b9b0126001c0168001002e3dfc18680e9172a236447d8ecd1c0a368c43280611c623ae4198842d0b0e37c412d8f3f02b634dc23a823f101a290c3598f911532007a00dc17708ae05d427c871e80332e4c01680010022005c7bf8b9b061a291c46c814f01d209fc5ca816100d2058c2eb84f9003200045c9801117360c3401688d902ae06140748b9502c201a403380ef00362e547c88b9300222e6c049830d1d723b34718802d1b4621940038df104b6381400080e911b223ec5298881153226d40308331085a161c79f816100d2056c78e802f11ce34dc069889b0cbe047c39d401b82ee115c25486910202226432f4019830205cc05a84570e3e01e200bcb9b029e13841b04011802200ac5c8401197360c5c5ca85f3005600b45cc811704fe00045c98b9b09c222640b08069087e00445cc83371f222e542f980010cf200b46d18865000e37c412d8b93173622647c080931e7e05847188e0513ca0af41b886a114861e44359861715320c3400f401189da044c05f80c5106611dc01f80c909f607cc04f80b1172e0494076802701ce1f5441b88fb024608ac100805a800300b40008db51c0a348c0258df11b46250406f80111c6234dc0214011800236dc00b8b950032006c04980011b6a00b400b8b9500321e247bf842d1c62368c43282790b4e290c54c8ecd1656004470280610582160479f8f1d004a125c75c8b971e12239c09e826705963c8409d883d1e5a3cbc3af8a0d0e823e440a0402597360c3200dc12d00a500660158db4802f2e6c18b4011849e38c40168da310ca09e42d38a4315323ae44748f08800338c40168da310ca348c13c85a714862a645c9816100d2381420f80551be20104008868f1a6e226c00b8b951d9a008c59586ff0002052c02287610035000602a802d1b46107c02080110d1e000400b80191e3a38c443282790b4e290c54c8ecd1656381403082c10b0200940af84970c522e5a012cd2300aa37c45cd802d1b46107c02080110d1e024c5c98001002e00647028d37113605840348b9500461bfc79f80291d9a024c69b802d1b463cfc7188e050e0201145338059059610047c88189004a0c32014c081059610040148e05005a368c20f80931a6e37c45c9889b0d1e05840348b9500461bfc76680411e7e38c40188761008a299c012830c80632e4c049889b0d1e05840348b950046) (ReplayFast.packedGroup 5 0x32002c0071e3a00040578b9304e6052406b812b01c2003c0048b99050a1954002806900be0c5c2c98b950df20fb42f9843f1722126c0b284f906261274251401194c22682007c00917322e4c0038f1d000202bc139814906ce058406b812b003e0c82004c00100120d9c00785e480132e4c0b08b97001200040578005172601a40038f1d0c7a055c0a980b9010e00445c980071e3a19543294011809e00040578b9304e605240038f1d01c201a403580a70305002618b8b95000e3c7400280cd13ae104c07480eb172e23640ab841700022e4c00c811502f2014c0108136800f00040578b9304e60524002806906420c5c5ca8015061a001c0ac801900122e640c0807f00ce03a45cb815711b204dc0a98457095200440098417002d004e0048b990002001c0028019172601a45cb8317172a0c840c081370be6217c05782730292136435e808f002617940074017808e24da008c00f04ad002618f8001000e00240ac834700be2e5c0058df11a6e064c12d8da3047e290c70286b300320c5c5ca830d085a3ae479f80151d9a0c840578b9304e6052401a87291e12005c5c88db50be60f3c56f85dd011a00e40128199038e14cc095843705560782003c317172a001c2f98b910022005c18f4011800a000418b8b9500322e4c0348b9903020c3455f80af04e6052442f8023172e003c083815711b217940828010800f001c5c8801b002e0c7a00dcb97000200640578b9304e605240348b99020e2afc0ab88d9020a006a00bc001064206c414b828f0032017c00a80af172609cc0a48069050a10fc2be8257041e164c00984a3011e288c18540078e8600045c980070e321c5c0958159002a0004005827300362e6421f8017061611dc0f4807700e5006e5cb8001061a0c5c5ca8321015e2e4c1398149000a003c55f815704ae00ec00885e4800f0004190800711fe0d9c009808f00dd001e18f801b00020c8418b8b95172601a40d88019035a1f5c310806f011e0c840008b97003a001c00980171731006e18b8b95000202bc5c9827302921ddc03481610fae18845cb8007079e2e6200ac05f003613ec18b8ecd172a00040578b9304e605240058df11a6e064c12d80351c0a3cfc1868eb9085a00545cb8f09004e30a427c82b1172236d437483150d66290c6d18adf0bba023401c8024804f006c5c98001015e09cc0a48015062e2e4c03480ff09f62e5427c8b910be602c417384f101d1005600a84f91721007e14c8016802b04ac000832117261c5c38c8c17002a023c00e80130bca005c0078b98802b0c5c5ca8001061a10b47668e051a6e064c0308eb9001637c412d84f90dd2)) (q (ReplayFast.packedGroup 2 0x9cc0a480d702560384099800f00122e641428f810caa001404a8003073a02f43d7805f1e7e0c3418b85931d722e542e88d23001a002c139807d04ba004c0f3846a802701d42f2400d866e3e447668e051a6e064c0308001001637c4093857f0b0e057435984110f2e36d427784f510a200cc12a816f136a) (ReplayFast.packedGroup 0 0xb9b0b622e6c5c98161000e3c740088b97000e3c7400080af1726))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000080000008000000004000080089008000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000080000008000000004000080089008000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000080000008000000004000080089008000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 75, 84, 87, 91, 103, 122, 159, 187, 205, 230, 234] 0x44000002000080000008000000004000080089008000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
