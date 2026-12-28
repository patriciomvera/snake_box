import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d232463889)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b4558a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12681c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x104a07) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b899) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0x104169) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x107151) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5602c)) (.fork (leaf 0x1e22c456891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746d89d)) (.fork (leaf 0x15626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x188f0a2ac)) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2b4558a5) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xf61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2ec598ab) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1578fe)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1d62ec5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23344684d)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1762d4598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2981b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a232462889)) (.fork (leaf 0xde19c31847) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c470881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722d454839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x114197) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5702e)) (.fork (leaf 0x1622b448831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c678c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2ec598ab) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b44682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10d18f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1887092ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59833) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec35863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x10f18d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101d9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1101f7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x11318f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc40198ab706ee00c41ba8b7886ef2274462437590ce2dea1b9c70b04290d9e5bc88c51886230a1abd0110466404a1a5cab7112a1cd454e43458f2e1e54108434396562e2a0efc1df16e50d06487891117150cfe4808c4311fd0cd65b7881f06690cf64338b0914890cee24b8bf509310ce64a78210866f14fc5bf433596de2754355433386960d14105433196e6059c27d81d4860f0d54183432f82ce1242196cb0f15e507660ec8b72864f244c486821486471abc5b7431b88ca0c562ad853a861726141854313939a27145c5431187820f0c105430b93120852184c6b316dd0c1e1a7820a860b045c08c821286072dd42ae809504c90c065f5879c85ff157429d42fd926224d410842fb8a760bde1de83bb0415073e5bd8969039e25b214fc92f053d0bd61c8839704250bce8199042852f0a5c74342f1852e3a12175c2971d050b9e14b8e8085cb0a5c73f424984923662171c2491b2d0b861248d9485bf09246c942db8492364213ec27d1b150b6613e8d8885af09f46c342c584fa3612161c27d1b050a061408d6c85830a046b542bf850235a215ec2811acd0aee1408d648573002c6ae42918522341a15bc2911a090ad61488d0285670a44680427f84fe3392142c28519a90ac61428cd2850f0a1c6634263850e331212fccb704be098c65442af84be3292156cb6d0bf10aae5b485ea85532da42f442a796d2179a152c9b9189226f2151c097089a0422150c947053f27c44db429d876e082a14dc0b504150a6610e862d127a188a14bce7b000239f20eac1d516e50a56084805b021d0a4e5198a3504210a2e66e8cdf050718e45bd42819ac2087c6b1427d9afe36040b5cb7302d62df2130cd6f179a35c2124cd8d0446363a121cd4d1a9634845e38d2280173434005828f0522351c1218cf71a0e3464005829104fe351c1218d491a5e34c46908d231a2a34141498cf4848734dc6768bb319dd002e14a8297052234241478cfb051633ac1428cdb05060924130827d0502090c0059041207e31aa005c00b18f1090e1218c8685030a04648427d84fa327a130c261195d09261248cbe85070a0c66642979a3a343214ac291051e09fc6998d351a42348c6868d191a0e33e4149cce519ba2eb466f425f84be324c10b8c9484bf097c64b429199fa088467f428f84fe0a2c674427f851e0a4413f826304be32e465d8cb3194e32a46518c9702f63252148c28719910a3e1428cd685170a2c143828319950a2e1428cd8850f33040018cc2850b333c10e8cd08507092413f8cbc849309841248cac84c309f41308c9c84fb0a0413e8c8e85030a04141903f207a31a2141c00b18ed0a061218c8484ff09241318caa849309841248c9a84c309f41308c8c84fb09f413f903d2076319a13fc00b18e909f61218c8284c7092412f8c98849309841248c8a84c30984131903b20723192131c00b18e509861218c8084bf0924644825f04c240dc81a8c6084c3002c637425f848631f2124c24904be40e481b8c6284bf002c638424998fe090e5b58c7a80172d9c63640098012303c005423b8012303400542338012302c005423180123024005422f8012300c005400780122fc40054005800a2e6c0034223800a2e640034221800a2e5c0034003800a2e54003400180022e4c001421f80022e44001421d80022e3c001421780022e34001421596da2da45c3421396d62d9c5c2421196d22db45c1420b96ce2dac5c0420980162d6c004420780162d64004420596aa002a0fdcb53001507e6501800a83e7222c00341d19112001a0e7c885000d070e44080068383214400141bf909e000a0dec841001506ee395800683731c9c00341a78e42001a0d2c6fb0005068e3328006833f1984003419d8c1a001a0cdc60b000d065e30480068327181c00341918c0a001a0c6c603000d0616300800682ff171c001417d8b86000a0bdc5bf000505e600385bd000905de00385bb000905d600385b9000905ce00385b7000905c600385b5000905be00385b3000905b600185b1000105a600185af0001055e00185ad0001053e00185ab0001051600185a90001050e00185a7000105062cc8008827f164c004413d8ad6002209dc50f001104e622d8008826f0d0c002412b86820012093c33f0009045619e8004820f0cec00241058672001207ec337000903ee19a800481f30ccc00240f78662001207ac309000103ce181800081b70c0400040d985fa000206bc2fb0001035617a800881a70bcc00440d182fe0012067c17d0009032e0bd8004818f05e400240c582ee0012061c175000902fe0b98004817705c400240b9828a000205ac143000102b60a08000815704f400040a982720002053c137000102960568004814702ac00240a18152001204fc0a70009027605280048137028c002408781420012041c09f0009020604e800480e7026c002407180e60002036c071000101ae036800480d301ac002406780d20012032c0670009018e032800480c3018c002405f80c2001202ec05f0009016e02e80048053016c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2dfc2a18c010a7d184e4038b76815f088405746118a862dfa29dc53b16fd12462488b7c800f001c422460f8002214a118c23115b108ce1198b488b2f08ec2cb40eb81d62dba306c6ab16dd182e3568b6e8c1320245bb4607900a2dda302c96b16f50c36000830c8c0725b45bd4601845e283a2ffc8cd16f117e64658b788bdb087c0a34463845e118a2f5c21d00e903960728b6e81df03bc5b740e781ce2dba074c0e916dd03b60768b6e86fb0df45bc45e9842e00aa0edc1db16e50dee1bd8b788bcf124c5be449b89362df224cc49916f90606111818083af075c5b941b5836a2dc22f2c1af16e101be001806e835706ac5b841b383662dc22eec21f0dfd09a61348b7484d709ac5ba426784ce2dd217cc00705f109b61368b74870b0e145bc438387062de21bfc37f16f1174e3b18b708b9f1d745b845cd8eca2dc22e5c8c316f117263af8b708b8f23145bc45c584762d422e1c8c916f1170657c8b7e8b7f2bc45bf45bd90162dda2ddcafb16fd168657b8b7e8a7b2bcc5bf44a58a7a2dfa24fc21d0c450afe4038b76856b200c5bb400980121682022c49f094a2e22021c04500862de42f28b70850f0afc15a8d551a9a352c2dd82b51aaa090c6a58d4d1aae1b6469b8d3b1a4e0a1c68645bb823e2dba15ac2b50b7616f415a8d0d050e34a468782b3099e0a2c15882630a260abc6508ba1194516f615a8d231a4e343414345bb9a42349c68682868b73394422d8e4e8b6f2ddc40f83ca835b06b45b845b5939e0a921adc35b06c2082a2d9cb7d0ac62df40b382808b630334064820a8b5f2dbc40c8637064516b65b9815b03c6077a2d5c2e900a204222d4cb6f016e047407445138a2632d2283c507200d169e2839004856b0ad46a0428b85163382267c4cf19e116965bc803f00d60dfa2d1cb75012e0ba4132459f96f6219c4f089688b3b231c5bc459b954e2ab41a1443396f610b42198b7910ce25c21ccceef07323bc22ccce230f9a38922cacf4113163d0a2c9ce230fa638922c8c2ef08a2163e366810a8b1b0a54109458b96f20df4082837e8b1322cc1ae89b88b0b39841778e5e8b0738c47198e231c4a385c5f68e0e8b033bbc48a8ef08aff26445c5457996de039c5db80e48aef0ca424d457582ce12622b7c0a9014e07522b6cb750ac6023c132456b956212c22b4c9eb136d12f619384bd042907760ee8b728ac3058c5b94553960e2c045c5454d862626f22a2c933126e0c5618a8b7e8a832dbc0778b9f01d514ce5ba80970a4b158c132452389fe062426e45158bae231224acb4b0bd90bbe1778b72805f00bc5bf447996e2054c16481ac85731cec39e8210851f12545be42818a0611e213fc2170b99054e0a9871116e109f65bc8895155e2332130c93d12720842089c10d1762044a124c9bb189e26da005c2610a2a092413e82851afa0a040058d0d04fe345415c82431a55002e15c8243051e34bc6a2800b1abd145627e8da684c336ec6dc85151b5209846d54515850a35e416c82e3058313f46d242858582145415a8d45050a0a3c69845159ab60ad469f8d371ab235345e48d4a856b0a146968d0d050f097c688428584be09fc68b425f856a14542918285050e144c12f45238516338a28ac4cf19e5144e65880591965144673680071cdd143e75480051d55143675b88b31d71142e7bb84511ee914262848fd915823f5a284cb790a123f5c5618fd88a132dc47eb84ef1fb1141e801846120010ade811823b20490a46815800920590a3e13f8d1b0522133c1478cf684ff0adc283828b04fd141e2678cf4851733741458b6f00fe337a27ecd9b16ee1cfc6ce44f39d3a2df41958e9a89cb01f45bd89cf16dd09961328b7489c30ce410888a3136d137e0ae81e303b913565b981e7009a0762267cced013233ba266cd4b1a9a1bb4373821489973ba477e8eff1dde3bc47718bfd1db513265bc889f13aa175446244c1842a088410944bf86420d6c18644bd90c2233225ac7c90f8e0c9a259cac915562a7a258caa118962a6a257c6310f39128e7dd84a31f79125e5248c3d1495123e4b38b7a891b0eb41d1821289132dd4201808f04250ece7a08f4313322dea14ec3b3053909be1378b74890f15045bf448187c603ec1f444798652124223bca1d143e0842235c73716ed1186586854d16fd117e369821483ff07f40ff820a88bb0c1401e80e888b7208c1668b7088b3206440b881d16de2dc402080e888af2dc40c4845596e205440f181b288a70c14109803d01e1112e35482d101d5110e0ff8074887b2294455821080b301645b9443b88ea11cc105443996f6219c4e5893b16121062217cb7b12da30f44b7442796fa02ec0688496883325a45bd440d84ea09b2201c26504d602ec1f0c27704250f764ca899b04290f6e5108a9887b32abc44d8a9a87af095c5d5825a87a7126c5e8849487a327ac4fb8b8a879f25444db43cd8ee21dbc5c5433992a20ce21e5cb770e5e1e5440243c9913208421e2c81f10090ec63ec8b8a875f375c6f643ab9c4609ec712439593f2270a1c9c97116f50d0e5918342871b2dcc0ef8bd103b10e2e7f582311fd90e265918b2b06810e1e7898f2887033e041178f8280634034018437788ca14ea1bac7c316e90d5e5bb880880670d5c80b403186ae4052017c54517ca14ea016c02d16de00c45bc89d5005e) (ReplayFast.packedGroup 6 0x2dec4338b1d08311d0e5bc85df157e171a3a0cb750ac6059c2d1463196de1b4431883228b3f2dec58e859e8e7f02f4060820a8e7321a45bd473795922a9c551473196f2139c020837c8e5b09a45e7826a8e5702f406086be8e53086c10c86aa8e4f1c345408a428e4b2b245548aa28e472dc42c586b70bc91c865bf855d005d1a8619387d50d411c7e5848b7f08c20804243471d856a30b4304471b8baa09fa373cb7504ea056c3734719831e082a38bc445016e109238ac7330e5e0842389c5d704fd1c4610581ff0dfd1c1651b8b7f08e311c45be4703943600bc2ac8b7c8e03053436ac1630bd910365b780bd0da90ede1db80bd08191bfe0a681830bd91bf65ba8277011e09a237dcb7b0c5a2c7434bcb7b10ce1a5a37ccb6f0c661b4419146f796de273c31986d1103e0c8a37ac8170de71cd440744bd897a2de2378c20b03fe051a141c28316dd1bbe17786088dd72dc40f386e9807e06ba373cb7504da2ed413746e58e6a2ac455246e386a2030435746e1806a03040c385e88dbf0c9418646dd96fe157429d86db8436086410546d596de0b2403d80e68d970bbc15a46c183160ad216ac2d50c111afe237846d04151af60d58bd303591ae60da86b783c6079c10943d387a62df2206c09500f610322b5c7350ad51ace5b882c9029a06b2358cb7f1612286c29e46af806e06842f446ad93c22dea355c36306ca082a351ca23144a0842350c3410f9e0c9a34fc8750c1d1a764e88b7a8d3727444e589cf16f22dbc273804106fd1a667a88f351e2e3c8234bcb7b1396106234acf9b1f611a4e7cd8fac85cf3e447b682e68d233d1c7ac468f9e3a3cda346cf1d1e61195677a8f0a8c7f0ac476f463d9d963b7a288cecb1dc91436288850c8c7738a471f46399c523912317c4fd1c2518a66fe8e128c4f37f470c44c1898237b215dc2bb1b9117f66d78dc88b0b0aec6e144f39b5e370a172c2c50c7e3bda162c2b10b0a3b82158c4f305620b141728e9089e713cc76642b18bfa0ac431e8e568bfb142431d8e408a13141c31c8e2a8a0f13f43178e1489fb13f43148dfe89fb13043138dee89830b6c27e8dd885b70aec16d8dc485770b0c15d8db088bb007400d8b6f016e1172015c00f001a085c029833300550e8e1d68917123a0e8c26042f3969a17f212fc25f0ca90a2e12f8d3b051614246a942c384be0b0c1798d3c87170e2c28346418c82141a328c38b0ca11a2e32086508d133ee47e446879f6e3f22342cfb91f8d1a0e7db8fc68d033e5c7d3467f9f2e3e9233ecf6505e119ee79f8f548cf33cf47aa46779e7e3d4a33acf3d1ea519ce7898f2a8ce33c54795466f9e2a3ca2336ceeb1e0119ae7768f008cd33bac78146679dda3c0a332c2e11dad143e2878ed8852f392c14b46639c9a0a5a330ce211c69197e70f8e348cbb388471b465b9bea382232ccdf71c15002e0058de48caf002c6f146559a760b0a12fc65504be344a32acd0f1a510a4680d829085c7406414842d9a036407a160d019203d0a161428dcc855f0a146e5400b850a002c6e74287855e36ca142c65505820b8c16c8287050a35ea32ac2af1b6d194e1578db4852340741484033a01e00ca283cfff0a0d19467fe85068b4f3fec2d346479ff2169a1c5cfd5071519067e9838a8a273f44289450b9f9e144a267cfcd099d0bc67b982f085d73dc417543819ede0e042858f7a87030e047c3463f9dba16162798ec885c33a5c170450f9d320b8216fce9505bd0b5e74982d68a1b3a3c16244f385ca14342878e8d09e63a7a287c50f1d5914362868eba852f397414b42bd9cb60af2159ce590565144672a82b085cb18f417285111ca6161473145118a2239c231ece3d0c77389c31cce110c5f37ec314cdeb0c4f375427ecdc105b70aec6d642c39aa20a2a15dc50909fa0b6c1618d731a9e0aea27ec4fd1b3d142669c82f39a1e3492131cca304c50ade650826285230bcc14882b720510a46148903085e70bcc28482b7204d1426148902e87170e2c7f485091fbd0e2e1c58ff28a27144c7f385091fb9144e1c58ff0899f133c7f285091fb5133e1c58fee85e30bc42858f7e85e30e047c542eb85d6142c7be42eb87023e22173c2e70a163de2173c3811f090b8617082e709e63a9a173c50f1d690b862868ec285bf0b7c17084f31d490b862878eb285bf143476042d785ae0b7c2798ea285bf143c75842d78a1a3afa162c2c505ae13cc75042d78a1e3aba162c50d1d790a5e14b82c50b0a39aa162c5111cf10af617882bd0b0a39a215ec5111ced0ace17582b30b0a399a159c5111ce90ac617382b10b0a3992158c5111ce50abe15782e1050e35dc16b42af89fa368a145c28b05be0b1415e8d74851713f46d042638566133c14582b104c60abc28945e18bc2010c5b746259ed63da44e88b7a8807100c5ba42fb96fe156417d4443843a02442214147843e06640b081468aff3d047a183b30afd188e10e86270c45188610e862f0c4508ee11d8b5080eb087403d80748aef2df42ac8576897f000425f461f843a02c404880748c3b2dec4348b0912d5186e10e809500e9103610e8442877f2dd40ad840c85ff2dfc1df82fe86370c6c5bf461987d22fd41f546178efe0a621f3c09f00e60f9a30ac08101460f9a2a1c3ed17620f9a0d8cb6f0d5a306c18441af96e206bc5e581b08a7f))) (q (ReplayFast.packedGroup 6 0x2dc20dec14f028603ec2c38b770a4214c429785190a5606f407d821f0b0e2ddc290852f0f1a2bbc4638b74837b23345b8871d0e2a181c0de882116f624ec57e88c3110e24ec57e8b770e3a0bbc0538153046e292c1368ab903f5221e443819916e5230e5bd893b1042116c0de821f04aa054c5258ab903f6231c5ba454d829e050c4618b7683f707ec49d8b23068627ac2a648cd831e05342f68b7d02c62dca443c5ed110e2dca463c143116a22a44db84510ac3025c1f440fb96ee14ac290853101f61e345ba8561014e231a2b0c14716e503ee298852b01f615840cc8b728ac315845be40fb8a56148407d814d16e103ee5bb871d0152052c07d8b7c8507206431b860c80ff01fc14148cb96e2139c45c48c98fde000c10948c78b462dca462c88716e5230e40b87150c0d22fe3c08b0f15f922f65238c27149922ee00183f9042515862b085ec917301040d640fb96e613ec07d48b782c6124245ac2a113e2138645484e084d32dd41368baf04d1076e5b981db174a0772456c2ef09a922660a682c904a922464ea89b8911f208c40f80e5007a2dba446cb7705de0ba441c871c911703b4444c03d0425221e0b18b7c81f72dcc1778b7d0ac221240ee849100ba03ec109488585d2075219acb6f0bbe0cd2441c60905de077a440c11916dd21fe02e81dc903b205c40e85e490fb025c085487790ee0a54240821290f73b6c77c8efb0b023b1c31e41d18bfe06740e8821490ef045c046810e90e7039c04d80e88da3025c1f1445f8da2117a061c1ad01861792438c9d5137521be12a80c504b121b608d811d171121ae09b821290d32dc43878ab10b91219645387bc8fb31fac16147bf96f20dec5fd83828f7b27e44db44018d3a114420089c08ec7088c10a476196f61f6430242b7856e3ed434488310ec10a1e3b18dbf16e62dc46d581eb050e371c6ed467d8ec61efa329c2b70ec1190615b86408c4b189433e42e78f7a189417344cf856e133a1c0c625070114363b1865285631dbc28642638ec61dbc13182b11dc90b5e3b782d68a131d8c13185091c890b7e3b782de8ccb1dbc33242af8ec60aba431c763050d0aee131876305750a163b18284858b1d8c3b78263058918fe13187630ede18fa317c76304c618ba283c76304c6141a172c2630ec61dbc1728f0a8b0b098c3b1858490c3098c3b185091c7d13063b1826309810b6e3b1826305b50b0e3b182630585090e3b18263048513f63b1826309fa386232dc00b0cb5196600586588d170adc345438b856e0e2a328c2b70ca1144e15b85128a170adc28546818f7a1a0233fc7bd0cfd0bae31282ea85e318947b382f090bf1ef47c9485b8f7a3e5242cc9e70b89215e5b78119007603ba42ac1650bd9214e105829d10a30c941f14063835a018c0d947b796de10b43db484f82ce09b23f2c3ab1c611f8e3f287e304290cae1958b7c909b03b45ce80ea8c07181461c8602909725044a18210909313ec0b181d4908f02dc08743a39dde0e8c7784845952a181a3edc9cf0fb5210e711828d1c4921061f983fb171120fe1a68353041520e63c68b748db3353436c8d4a906f2dd42b1816704cd20c67e28fab1f5d20be7dd87ef1f7920b613187631b7e1302415c9cf137120a64f889c2904f01fc20c480d913e202e4e589b890132dbc0748bab01d9201e03e827704b920161cc8ee31d8a3b3a400c0330fff191c01887f68ffb12b45be47fb955e2a8a3f9cb090caf2174522400b8ec6195c3fd8dbd0ff21fcc00547fb855e002a3fcc1eb1b511ef67c687051f1d1d8e6b781531ae10ade5be876316e5098e3de82630bc20ada3decb710ff2098c3de8b6f0bc60ada3fccb79056e011c13147f7a0420a423f9c28705091fc6324849e8097266c247402d809600b42f4428185022df23f7ca8114fe0852282c50509f62a723f6c50509f62a8a3f5cd4d023e352a3f4c32908820fb2029c05300691f9e50d8afc806b00d42f447e1966215941f647df96f621a43edc63708311f6660d8392809300b402485e88fab13ec26e423b956608ea044c0390bd101de04480768fa7124424c831f019e084a3e7cb79064e085443185fe8f231e442ff47cd8ab6151a3e5cfaf1f7d07c66e881f11ba51f0e71187d71c491f066ee828b9b7e13ca12fc15d0301090e12f824305151efe6df82af16e6377c6f081eb1b8e36a414347bd856e010c13147bb9d9e3b8a3b6cdd10eda374a3dccfbb15023ef23dbc0eb00c2039a0f5cdd103d6374a3dacf4107fe3d0a3d9cf9d1f5d1ec66fc8e008f5b044424083048f57388c3ed8e2487bb3d041ee8f428f532adc54d47a78726067c20c47a59436219c557874c8f470c94248479f8a0a2dca1acc35f06b2082a3cdc08b015d1e662fa89028f27286c557870d06791dde3e287768f0b1e145be4791982a17e23c3cb7910ce09f209ac62d042104be6a68d4b025e04d41094785864a0f4a3c1c50100111dde3e58b8a8ee33ce47a7407780ee17aa3b7ce890e723a2a3b5c0550dc11736193821510de24220cdc5c9033617323b3cfa10ecb3ecc7e147639fc214147f147618d16142c0198647058200c4171475f90ea216c50e860e8ebb1f2410a47559c02385a3a9c59d1872170a3a7cb79064e0854431827c8e9b29140dc8a4c8ba3174413f474996f22abc3a3c867033b171c0ce85fe8e8b) (q (ReplayFast.packedGroup 6 0x254c152896f0d3a13945bc8901139e2dea0fcc073010609620d4cb6f00fa1502054c52d1802254c28f851716ee261c4c7882312822dd405482b50746261c05482b50a5a145c28f8b77131e208c4a08b7518020f3460085b91c72210c6fc852d1bce06a46d4867d1be6381428b851f130e2ddc4c788231282383470d8e311c8e0af416f8d0d12ee207c69182c310c617f43e08df11c02385c7168e4305660b5c76a865b0cc20a5c287845b129208dc34e857912ae3b3c774866712a63c1c78b83870bc2054c55885d303f2114412c808310423d047cc82211eae0b9c4f88f2c85cf19d43128971099627c44fb8d371e220f941738b7d1f5620b479283290c523ce476d863b1e9e3b8c1588f6110f60bac787885b1e423e8479a8fb31e96112c33f86828897147c8048c010a5e3fdc4fb82e71f86194401989251f550f364c5894c8747262c4dc42e79f763ef44178a7d079902a62dc8e39108637e42968de7035236a433e8df31c0a145c28f898716ee263c41189411c1a386c7188e47057a0b7c6868977103e348c16188630bfa1f046f88e011c2e38b472182b305ae3b5432d8661052e143c4a4823716ea2dbc4bc845b1e823e640a98221003e30044a98f0720123d5c2978ff705de20ec69b8dbf105a18a431d82b11da23ba433382a50d3a15e422585e112ae02cc2888eff1e2219c44c88edb10f625bc7878b791e4e0e8c33b8f230c4a3cec33f8f4f1ec20bac42d8fa1133e27c479682f71e6a3c5c05480a71e961a347ae869107020b9c42f87ff1f3e1a547e58fb51f8a131c55886890ca207742e980330ee61fdc417899d0061267e60088a7129926767df85130c8d265e7a5899390be3d741c049918a5a145c28f898716ee263c4118c01129208dc4bc825901062dcc02b8591114e25324c7cb770042006415f860705de30d4201808b16e906a6296851f1292261c11b8b770a2e2f2c0d4894116ea25fc60089530af21a74152497f903e25a211bcb77046e01f4039897f16dd25065bb802100320f840458259128201f440f8b6e88b7027c22d498b916222bc4bd472d8042006439649878e6a2dda396cb7507c2022c396490b94f23ef22c4c349121616224c2c72d16e9260e04f80a504b1260604d80a104b125fe40f894092f71e2c3c4821088b72ddc052808708b525e65bb80a10102116e12c845b12811e6e010801f00321e6a2dcc5b916ed1e6e1f0879a92ef35340918d4a90633e647ce8fb50d121a2c01987f70062191c418850a92e3229c4fc89b692df254c15289cb16f5252628b852d00420064600895312920f8412b84e5054925264a48b7112de1cd45bb496f9802254c4b784e5054925be2968b750a2e09544b5496d962e17124b5cb7708b625a615f8c350c0d259e47c8eda92cb11dc4b1c85d0c1d0e9e7788eef074e25862c08b7892bf3bbc2c0837116f125667778bfd1de1255e76389cb16f5255634882e6874736a45b8882d0c5218ec158863d05ca19543b683a28fff3e7c7da86891f321a2c34a80331f8a1ffa4a9c93f16f525361248b7a92972ddc45788b1128a08443c48606929330044a4893f16f525264a484e5054925262968517180209541648b6f0b6a2dea3ffc50b0ffd251645782b892832ddc15f860705de30d413543c9913e0f22496cb7f094a2ffc308492b96ee20d440a8608925327e44e789c283672dc40da8ba3036521364268b6e924f1c3c5588a44924b3d5c7ae838110be3e747d78fbf0a26191c01887f692472dec49f85b49243049c109491f96ea38342cc891b9c2e38b23eccb6f1a461f6248cc6651c8e19b415e838705be19d476986251dce19fc77e86831e221a2c79280331e721fdc7a780311ec2191c175850b0ecf216c3b344df89be2dca485c9cb16f11f6e58787da92072c2c526479b860a1e6a1f0c27507c124065b780410592039207ec49101fa1262385c70b148923be5bf855b040214fa463c945129208423eec9490c9a127a2c9ce231c4a164c3ee8b8a8b07046c08e8045060911fe71985831c1a385a23ec47d08fe0f8a405c93b10151fce3e187ab042912a62548b888fc724ec2b7c9cf137114ce71187e31c49138627089b683ef019403480e483eb07d40fb8b8883f7024c2f541bd816202cc10540fb8a56148447780fb15de15ba07dca1b0a5e14c4290852b0b0e03ec0de88ef03f6148429588ef16ee1e342b741fb96ea07ec5bb821f16ea231c0a98a3d16f61fcc1a2856e83f714cc10f88c705de2ddc0fd8345120114ce5be80a70a6516962c585a492031c740a68b708b4b169410948f390b63e82477c5310a562dcc36a8b7c91cf0ca42a148e596e2063c46548d990362aec2e248d78c660852469cb7d09f61242468cb7d09f61262466c4ab16f9231602e8212918704245db810a8dab066436a487f82a6290a0deca1b037915be5b980a701522ddc5be84fb0932124406380fd0426230c38e82ef10fe15ba461c14d16e121e63c6887596622bf20fdc8a30c1e21d443c8542837b14ac29888c5119a029c461821f0b0e06f419c8b770a4214c45bd8153117a292c42e8ab9157a0d141088afd0e3a0bbc468883503f523461328099093e258c15248cd829a2dc2462c8c50bda06645b948c396122dea0decb7b161206f2443cb770e2a0f12117c22f171506f65bb852b0a6206f43c0854d119a) (ReplayFast.packedGroup 6 0x20c23f2c7e51a1a20b2329c6590ca519564d1865484c71f9468689a504c5142668687e50a1119ce4d18672870f268c1c342bb9a1a0aea31fcd0d0fca18fa317cd0d0fca18ba283cd0d0fca141a2c2cd0d0b09218668687e510c1130668687e509810b6e68682da8487343412143af8fca0eba27ec7e51a1a13f232dc7e50cb5002e3f2800b1bea382a019c659006500c632c803094e3268c7874a6f8fca37ca536c7e51be129ae4d18f1094d3277c2f1860c94cf10f43e0474593be1d12398c8a70e611d763e3875c94cb273c4dc4a638116042a530c0390199297e01c80cc8e63273c41442e596f210b439842c58fca268c68682c50caa28ac17248018cb219444004a5d8756383252dcb7102a206cc52cc0cb04b5295e4f482210fdd29565bf802f041a0bda523c153148e316443f4a539c5e37e43144a5180520e3a527c6a50b8d292e55887351535292627785e491732abc5bc84ef156222e45b84a4196122dea51fcb7f12761ac251ec563135d28ee38488328f3f1e7c27d8a98947327e42f8c8a7137517462f885d08c7318e41594a3793f2276a51ac4ef153528c65bf8b0b0ba528be5578a1b1535284641d87750de9016e02d8067071905664338a10829305640a485ec945b2dfc49d8670907315642b1883916fd28ae4ac8eda8cb32df48048565201511fe3f28df30cb10c2670e847e851b0c8c609830885130a3414482129453062c5b947e59bce080c6f4478f96ea383c70d87e484072ddc3c7820316e9289e094810a8d5b1ab45bc48a391e63eca38cc8a3115208420cac1950e31178631d82b0808f17840238b708f97144c4c987ca900f0b244034a239a1a34dc3f582da944315742d142c39a1a0b0c3ec49e19c06385c4f04a1987023b9a44dc89b1142084250bc20b142b02541f14a13955e293236cc77d0efe0842161c2c304861b6469b4a1196f6272c1c94a0f96fa1afc19488b68bbb1cec2ee4a0d82a62912503c08d140d1d8e1fc89950ec517e602180410bf1282e2b186d0891b3bbc2468ef094130acc7168e428dab3bbc36a8ef088171a7420582a4940f0ffc30c4a058196084a501c0a104251f6e3ed8b7a8567269415942b1934a0ac215ec9a50579198e4d28662852f269414b42c5934a0b1231fc9a50c7d0b964d282e4940327544e147638ec6084a277cac109de2de218bc3170619033606680510bd124665be83290aee02fc2484875934a381c32e8e1b052e1ec448c4071928e21d2036c06d00e2099224ec16709391d9e1f6808707c519be2ac85650b81132e7678ee90996199c788866f1e4a19d479c82371e9e1a0c28b87670ca50cb65bf893b065927f65bf89470b7d27ee40c880e93e7287c2724075841e0ef404980748fef3c8479d867b046e1a0c34580330fee00c4323850b1f863ecc47985171e9e1a644f6c5951e591ec6718847f0b321ec24aeca1f0ad5256e0cf895d12b607424f4c8cd0ffa084a4f2c69d085a26e449d8b7a8ee737443b98dd2923b3bbc48e8ef093c30eac71649dd9f323e72464c7fd1191165e2a5859689d313a45608b7893b7272c44989c093b3204c4108b8a93931a744e58730938f05140a188b4937f001410a48c9919a23224dec07d01e126d605f849a8f3701f43cd49b3822e01f407249af96fa059c469427984f209cc5c447cb9f3a1f2a4d6cb6f022e06a24d5c89d10150a7e453829e89df13bc5588b709353025c22283e2934f2dfc50d885a934b39441668e4e850b0a146df8dc693473c1c782893f16f526863cf8b7c83fb07f4234885488631094218842917110c6618c830c933f2dc440b8868933b2df42ad832e93230654029498b948e30ec525498796e606240ea497983d207945c4434594360d1457e49738c56127a0b2c013001e2df435f855b02ca0a3a14ac4450529259679c8fb31e9e145c47949579b5617f45b88ddb1bba07ac6de84f28adf09842b7494992a615bc5bd46f390761bca4a0cf4b1e9a1654796868c924b24ec5bd492390961f0242fcfbf0a25216e49d86609093388c1448e248cc32c2433f447190760ad2140cb7d0ab211c4140465d8cc219747118e251c36383c5f68e0c90672c2c5224823939624ec4e147ff91622a6a3b7c461161223ba340c011002e0a74190844107c519fe5bf853d186e16ea2c6c29d088a12042c642f185e21a0216bc2f10cfd0ace15982d6855f0abc6ef4285850a3782340c85b0d010bae42d8fa285c30bac7a38f5e85bf0b7c3b782e11db11f7616f8ed487030b7c76942eb8702217a168cf6305d50b361668b7105a220cc5b747d38fa62df23e0c16912c91c0e3828702889724cc225477b876a248a029c0b300a51d7e0cc88488ea7226c3af471d8efe18b424f470183061c02357c3550d5d15d65be855b0ae900d602880348dab245c246891d0ec512a67dd8fbd094612a234ac4690da9180e3018b7a8d231d4c5bc44938e3a2dda07ccb7d01f204ac24945fd8a1a17f21d1c77907451a2645888af042119f64338aaf0b8d19c658785a08c4b119c300c4690415174e3c0853c8b732c245bf452d90ce2c744b9451f90ce2de228bcf6105d5143e276859689cb1c242ee445b93b61802225cb0f079b1dec43a43a38c5a1f72173c4470849043e0878ba5022108de312867e806b02cc0c38034815314b428b894901522dc45e589811802)))) (q (q (ReplayFast.packedGroup 6 0xff62228afe87eb3d047a183f507fa2e2223dcb7f0ab229ca0e1c1f3038510ae44e8b1e83eb391c15e413f96e207d43748a82821b3eec4f48fbc81a7034c5be86b10cc2080c3a08b7281a7034c5bc8b711342229c58f8a29021a10ac0868445021a2ddc4d08b7116fa229c58f873d14522dcc5e8855916f211ec00087c106562c3409f8a5f106217bc105447b838e28a45e882b9043a04fc24f442b96de0104216837d0d66103441f428f8eea206430441c796ea08043a0413f97a20d4c41f88310bdd04366d58863050a11fc5378b7713422dc45be80d3114e2c7c1438a6d1c0e19745b98b7914521bac0f58ec714ca21945b78d2314460b2402086b3075e11540d78f991c060c243318665021a11444db410d838e07145418b7914ca2dbc02082c910ca3d5c4d08b1f0a022f4427a85591d8e3cb47e588c30132023404b821316ea294c18f8e49057a0e0471c8e43056610ac00081bd1f56043478b84cb08f60a3c095858306f604fc16744cb96f224841f6837b07ee10dc436447b88f6149c29a8fbb1fee132a215ca650e7a0ae44bd862113721a742bc42cb8ae610ac16548318ab2120c58686be893f08742ac878b12e6297c04c86bf0bde214a1becb7900820df2069cb77134213bc24f8b711342034c51488a7163d127e5bf86b114361e5c3ca843d1545034e5be8b7916ee034c42a80d316fa2dc45bc84ef16ee26845b788a715462a743828a1d0e7a0ae45b98bd114c208741da855912f625cc04c844507c60c94418820d107e127a418c701107e20c2530cb750402288242acb71076a13bc4d08b73154226845b88b73076a13bc45288ab1166196442a86df14c2083424f4aa195462a743828a1d0e7a0ae410e8aa1041a20fc36f849e95430ed4380883f0dbe2986277865910aa087438080350415215610e80350d7d20c6277865916e61c0424f4659857211dc550449f843a298410540d396e213bc5bb8b7d13423f2c7ab85b510ca229c5b78aa3153a1c1450d8a1d0e7a0ae47d58b73043a09244dc84510d3a034c1008855012e0ba442880511185034e5bc8b7117462dbc164857900fe114410e8b751c1a25ec24f809901a608341148851036601440e288c281a7140c76d84510a0219644ab8a6d16e22dbc1648b791f322e8c2768ec71b56218c142870110a200d402880b306d2230c4048eef1c7207140698119023a06d42548151150620c2428c55904160bdc42849218a8601ae3b3806b12412c866ed8a6c963f2a7462c8a9890633cb4537847f1fee20c258dc83f0dbd285e14e8a168cc32dfc50d8660962b15242a344ad9f323cb479c867b046e3c8434c8f350a2e3e643fb88f31f763ef43dc882d095a2c4e45d8996961b0ef457f4855829a215250ac3bd14291de631687788c873be453842a385d20a8a311c6430c452c1e4e582a4873f0e7c13c4b0589e60eba580c20d041e082a03bc0bd00ed1fc602180410b8d1de63bc87f0886b10d41c141f59e823d0c54183fd07ea07d257fc09307c51a464ef869084cf2f84133425982c2168a12bc2571796096257dc3af1c052be624083e08ec70ebc31446d59e823d0c3da87628b4f133c018c5a70061195631e86d50ca92bde7688ee28ec7266c3b14af59df229c47904633961218ca579c86714252bc62768b88800b0a2400287f294a7380c5294aef8566380c7218a539c1a247c70b8a5290633c5c4184aed9c860aca03cc0790bd521ae1f6876710d5186e04a861b090201e41094765812e16aa1c1c38316f1165e2a8813d07d90e163b382f485970b2c2cb4383870a2e8c1c140c98192024c08446538d0623cc3b2865295d70cac1f14691864e1a42574c5db0b392b964338b090f4d2b865be84fb16e52b7e7dd8a571f792b6e50d86e495b33c8c79a8f1712812b5e41a83d095ab27e42cf42c7858e1792569c08d021d1abe02880b30d5d2b3e1088acd8bee09fa37fc2dd021917be10686fe85e70bcc2f744bf897e082a565c093041500ae01b802a92b7025c46142cf859e10dc2cb459f939622744e14433885a2abc58e859f086618b444d895a958f0844325c64b0e3918fe31f82c50caa0e661cc8ec4958b18f432a49899312180a1becb79085a0df22e9cb7f161e174a561c31314ed2b065bb87350f02181a244c6e709112af634487e28243023409083f3015d17662ec86d303612ade0e78214956b0ed421687168de71e343794ab390ce123a326c78b0c992aa65bb87350c0d25261da8948954f080c3034197832e0c8a201c4810805022652f805116f22abc44a8088953f273c306485f887a1a7a326c64d12e51a7e42e8a1d0d3d1d1642e869e8bd31a0c479885e8bc718dc3a24089811217a45bc85e313be219c2e34a8782a20602541c7b504262a067a083f91e8529ee5578895154929d61068a748e6324bc3984a7787a2270a42fcfb31f3a3f0c7d7885f100122ee7a08f430f6a22ec1ee463390ce1062025c633009524265be84fb16e5070e0e1890883fb05340fe42899c460a247124a75829a17b2539c3b5005d1a4634885db09792776110821482bf057c0c049a5914e24a24d1c63f0ca924264828c17121121d62fb871a8f973d2c3e547d9922e085225fc2f7097d191e32380308cb334343ec44cb9346196426547f78cb21fda418c9a30cb221d215bc65905d6277415b482d8cb2) (q (ReplayFast.packedGroup 6 0xb061c082c0969b0bcc156475d927a0ae44c446d382e21c343ae460b955e225455143db927224f415c83da8bb72dbc2ed86d30c1524264d08b77169a24245a9c939127a2d4615c88028c8b3cd47688644969b02245a64b4f8d3a27025a6cb7f127619845ba4a2396de348c5114b4b9dfa19ca5a4cf170d192d1e2f0859903a52d0e0e9862f16852d162c08ec6968716642f04b1783c606ca0becc4f02fa098228fc51f0b8d233e43388ce96232dc416488ca95c33b6c2c08ac494eb0d4455a4a6182de0f7250acb7913be17541b34a0f80f2082a4fdc62b1612219c4ef84188c8b3b8c57a42918c8a0dd2019c0330521262644e8a9c901f20644074111811a044217cc12505f115861da85608c6b2c7431a47a78c7229841594561888a158231ac635131107463d381d10725248e7a582d0899b1f0c26642e7816e0b9a48fc7dd1dcd23be01d81ae8c3f3d34168421b8436187a43cc2f703f5215621d84be80a7014c03a820a83fb13a42738a4d148a06e40e8418f831e07f22b0c55d0ac120c63848a4484b31184584892c81132b84044421996ea157410c825885cb2de41a882e48ebb1dd43ae879c8e8b01d4357843a8c23157450a45338c561062038cb0900e113d62ac8a5505f5131e48f8aec894b2dbc4ef85d50505122e60284a487170d341a9892286fb28743a2422d859208b42bc42e3848613ca160cee704533bf45374141876a14ca018cf9f1f5e3f14285838b058200c417140898112050444a8828838b010421680e68283131c4d08b7d01122dc45bc8b7713f605045848a1b10f220c45b98bd1038a0df427788a71545050604489a1098e2ddc42a89fb11de2df40a0821d16f22dc43088a2916e613d42808bd1045203043958a750e7e0c4441f848a8c232684401448b861a122c017422996e20b2c164821d085a0104074822910da297c2a7854906221afc106861093f7022414f48ef8e62022242ac85f10611ae63ba89fa8a67156429d44cf8c8629c448e863d0a661782263cb6f0e6202220a0c4c7028100c601884cf1f823e64349447f9bf23804313847e8d3f2c4458b83d0886b3cec7a7441d888a0d1604b810e828305040448895105109e65ba855b040223bc120826883a737e428385e114ba0ac20e2cb750d3e2dca0a0ca0f16de2de45bb808916fa05045b882c9168628a45b98bd109ea217c10e829f0ae630040e28a0f16de2de40448b7716862df45b98b7110be05a414f8c010ae613d45e88a290e7a05041a28229083a21541be41c596ea156c34f820104f209b40e281d303661b840a686bf0dbe082a114cb6f085a08745b882c9008221cc073880910da297c35f8a7514d620fc105822906321ae213ccb79073e10d413c4b439342200a535c54f0a9214fa1cfc279074a0e7a42fc73b10be0ae2507c73101111a7e4598353069a1a7c15c821d12471afc388434596122cc41a248979f7623247de482d85d620b2009c013001e283a43ac14f02da248a379c81f0de5055e0a181568cc7225c43a42df8cc60b7a14bc29705bd1996331866485b30a5c332403380660b62160c033058119ce535867295ff29ac7934a6f94d63c92157c2af14dd0a161428a6e857b392415e4a6d9bba29b22b2c56516f916ae2d58b7488e311c45bb4ae595fe2dda348c69116f10a3e1478b768c6718cc5bd47d98fb22dda534c28f16ed17662ec8b6e94a724ec4d2493195ca2dea3a2c9310e8928f651e8b7c944329a45b747c1829e1f0242dc85b16fd1de65108b7689db24f43bc42cb89da0b2a015c0b30055178e2f18b7a851b0a345b74075816201d219dc33b16f91d7e3af8b728a1314245294ad995b22dea4f0c9e114a52d0601d811903ce01340374829939620a237fc86d0dfe2e2259fc07b0c3d2cf6048810894bf0d4c52f408596e2060c3594079810a01e24f1c9e312d921860c3818304150ac643082b094bf061c52f4a638246298a597ce2d0c71142659789e0873f0e7c1f0425582a60952159c50905650a0e1418b6e96772abc4338a4493eb27d42cf4b39875e189a59bc9cb113a270259ac527163d0a1e1438a6c96670cac3b3495792ae29b2538cefb14e1149e557873b0e7a226c2934a2190760a3a2d5c559076a26a41928445012e288410c821b0b6216ac4294a678e7a299c15c4b2f94c238b2035c06b07d90ade28b899305e20ada118ca7904612cb618f8542870b0ca41c241299a9a04a46a54b29913a286c3fd4b27889a2c320abc1570add2c964e289eb13812c1615c8aff8eea11c2550c8190c0d29ce08c81e700dd1c76324871c94c31664707463b8c760ac24accb1d124306d40a98a4490f7025c17488c29063229c58f4803914e2c7a3ecc83b10050b1e0f282c68dd30bac7d942ad80b20ab231dc7630c7518367778ef1123a1f620bec17d0c19065e0cb860c8cb3154419b46219b562dc45b98dbf03d62c122f7ca7112b221ea265cee30c85034e38287fa8113034c215808888ff294c1d58e2c8857268450d88950ff502260698b7d08fe132c0698b7113420224514842a899711ec24f408996fe2df40698b7708fe2dc44d08aaf0996127c1da8b7317a229d444a8aa3163e287439e8659043a107c36f820b006a02245b7452788ee2a8a265c49f076a107436f8b7317a229d42d8449f939622744dc447f93421c14557889d1545) (ReplayFast.packedGroup 6 0x79c01d8920826b1c2409a41b9948a29340dc84bc8dff247415e46fb8a0e1e9a37bc11715a50ac670782b08dcf082c35580cc8dc734dc3f585848d8b1f4435046619d8a2b8231cc7051675034e23280d28c272dec49e86fa8bbf2dfc19c853c8bb3119446941f18eea28443608b7083db37446e98b7303e207b2084c0990d8a04222c4cb7502b6168a2a9c78d0b7d08ee4128b03047508ce2a9823288ff348c5b78d370fd6074a0dbc15114b206da1d7c9cd12d90ace161850d1b8e2c8427983af08fe37e428382b314ba18e22b3c2030925149644d87c104210d762ac8329164e0d6a009c01306922de41ae88b310162dfc2c4892f0492114427f8b7d0b6e15641948b0d06b512fe449882888bf0f2450042f596ea059c29240ad84162c040de807880ab0bbc37f4013897e004c5bf8b0908be1c1402a87e3127614f43ca87970d110156220801316fe2c2422f87050bb216ec33f8b750ace14f43cb8203097e02b427f8b7d065211a423381670bce1bf402a86130e2a217445e84ab0ffa1e4202ac6fd16ea1b9c13282f5012a0e3c02a820a8bb3004c49d8b7e88bf004c22f8b750b6512fe00984bf16de1bcc5ba8b7f1276198225fc013097e1c142ec8b7f161224ec29e87970f2a256a2ecc013097e1c140568b6f10b62dd45be846908ce1b8a25fc01308be2dd42d9445f96fe1e3451f439196de0b240e24379812a246a18ec2011c19071e1c386748027004c5b7881f16fa071c5b04013815a004c27f86af0e8a01d425f85b6859f0f84432426f88820ed41bc41e18ae20b3a0d8c2ed0011019e41d8066820b0c741c8838e81b7062435b81e0819f264410540ad80ae2de44e5886709fe2df42268329019d019e3c58492805b1d1c5bc401380262dfc01688b306ba0d245bc880a805b004c3e58705005a019c5bf893b10b62dd437985b516dd019e27f802d089a015c08287cb01b61c14009885b089a015c27f8b75012e0ba4151810b0dee16c405680b904de078403383e082672dfc3c0832c805b004c3e58705005a2dfc49d8b090a7a1e543cb895a805b110422f8b750f961c140098b7f0e7213fc58488bd02661f2c009845f005904ce5b7881f0bb206c45be85630652059c2f386710ffa295c00c8790805b036c5ba83b703421c1439c8b7f161222f427f8b7d0ac60ca4234816702661b8c39f85e70ce2085c0168b790ffa084c38386fd1096080c29e445f8f961c14009885a83632dbc5bc845f0bbe06c23e5c7cb0b651b8e1db86e304150d9e4ef85df06cd1f2e5ba87cb002619823e5c01312762dfa383cabf0e0e289419e470b85d22dd20f6c1ed042519c608a86708c270bbc30946019e6a1f2a099c0db0c0104b60968133042519c607b85e68b972dfc3c0867088bf2de42ef89df16122afc45e870b0b9607cc22f451596f2227c28a4613903e184a4adc9f90e3209223c8c21305ea013c1c743798e7e10b4212423384662e2a17ec2fd158d06860d08378819f2de41c78893122a1d0a05fc0bf019e076a3a1c79116f11bfe0b581d482732dbc37f886d02722022173c9cb0e85004e39c82e7127e0ed400988b306922de455f89cb1382237c2ff401385ce0ed44ad801316de24fc2da401397fe13fc35782f70025256e27f873900ae2de455f844d13962d7c1948b7c910f1cd44b5486582b609c23a1c89d13811c065ba82e912350db6106870085cf1ce4173858706da22cc1a48b79157e272c2ff874316de01d41ad821f12b6237c4e0436d85ce161c603836d103e16d449c893d110e1c5415f8c3516ea16ca1b6c36d06522df21b6c2e716c6219422684ff00ae0e3c5b786f3180e1cd41b8836d16ea25ac2bc807d05ea2462145c28b0ff22c8248ccb7d0ab224625b1c4ff0e72015c2268b79157e272c5af832916f91bce02b82e90de52d7e5af8b7888c720d42de411d823a118a173c2e708ca2df25b0c73512d10b9e173802f0ab22df25afc38f112624542ff490b92163eea5aec07d01dd1d0e45983490e852d6e4bd847090cb21942328b7c90cb21942c382e708f62df255ecabf12b72de4627893d04c20f2428a486590ca313c51c491b96ea156c0b38264909f2dd42ad884e8d03205c36c86068a47380448d8aec89c7139c29142cf89c60b3a145c5fd051629b2173c2e708ca2df2173c73505cd16de5be85590025041607b8105071d0b9e17385b705ce1a0444689ab16f224ec2c4895a8b6f2dbc40f85b70c0e1e5c55e495b80ae13fc5be855912b52cf63c686a300e1256e5be8919089a0ca4461838f011a0bd23d2c6af04151bce226895a8d030b9c49d886485cf0b9c2328b7c85cf0b9c5b7881f0e721cd43798b0914362ac452281530f4a0b9c5b78201028e1cc434047a596ea1e34303468180ae157415180970d0216c237bc1a10332082c2d88b3c8de70b9c5b7881f0e7213fc37b85d90de62dd45848a1b156229343f7857486f3066410542e7876a0de45bc842d0b0e0d7417346e380aa1b8a1bcc35d0b0e24ec55f80b71612272c44e87a506f20ed4220842486f31ce41bc81d096b31e0440b860690ef02dc1748097088a21da4f0c8190c0d06fe0e081bf1545247631089e08cd33b6c33686691dde3bc448e8ee7122e0e043f98b579c5a0af2527c9df149d2c6e58d820a84a30944115833696ab090c1618d370ef2348a32cc5490cb1))) (q (ReplayFast.packedGroup 6 0xa6e1a88b79082e108435580950bd601fc21c402781ea009c14d4295812e0a5226cc6bd16e1135607e83e0899b154c5bf44c596ee1cd434044c383ba0174502445996ee1c54340430f861e0c5a1ffc18916e10f2e60985c2877f228415c871a874324bc4fa439f96ee206436c8606810f0294043827080bb077402e81d486e727e41244371857e30c415a405580aa075e5e981d686332ac45578b7100822de212bc11f0d9d091650d8a4a84672c243a340178e6a1ea2008c01700220bdc2ae83e283df114422289ba835b26d4248413d89e213dc436413b968613342f040fb96e6119c0d08b7316fa13ec0b383310aea03f40ee80d11189017e02f8b7281af0c3c18c40d596de00f408c80e8814f1424576405f86e2161c5bd805f16f20f3202fc0a700be0c945be405f96f6161c02f847916de1abc2978521035a02c44538248816311444f883e8814f2dec2c3805f0a5e148414f8542813f210c0f6405f8b0e2dec23c8b6f0d5e029c04f80fb0162029c04f807f0b0e2ddc5bd8c0700be2dc423c8b6f06e214bc29080d50e72041c06b861d133626644ca8b09104e095c249813b106a20f45be88d307a6057410983131192000c55c8373148504ee5ba89ae81ab301c29783ca816301ec10540a78b0e2dec603805f16e211e45b783710a5e146429085310ae215ec05880a7073e03545db83cb16ee035c12b810716ee0a9434e8b7d11a6057439a83a081ab2ddc152869d111a11e45b783cb020e035c06a8b7d11a60f4c0ae8583110e150206acb6f0e5a0efa053c05f16e2161c5bb8b7b180e11e45b786af027a124c1b882a5111a146429085310ae215ec10581a101f602940438985106a20f41ff83f307f60294043898516ee035422c8b71102e27344e2869d16de054c05382450af2010c5be88d109f6077409d8b8903de173c55c877706260d0c53e823288b31a545be40d5930603521d0cb770c0e0e844478212877f0efc182888a87970d3c186832516f90e7e0008b770f02205c2a68b0f09260f2c108862d0c2e1c3c0fdc09906021e743d08984816302c40fd413d8b0e2ddc5bd8c0708f22dbc29785310f1a0e7c5ba8b3f0de103565be84fb0332058c46881db027a04ec06a8b88884f3d344c943cd93960a921d0c98f059a260a1cfcb770f1a2dd429785210a622cfc10580fb014e09dc134437192762dea13ac1bd04160144089405f8b0e017c23c8b7a820309d408040bb96e6084c35b80bb03b5040613b839f07420ea4109405f96de017c08085190a6203ec03e889880bf2dbc02f83cd06e22de45b786af16e50f3603a820a86e322742c38b7b1015096e4778212820304042738b7904b507de5b986b7042605740ed410382ce0ba4138410196fa07dc39c85310b0e2dcc3a0837116e62df4213805f0a5e14845bb858710322dbc1e6881916de0b345b984fb022e2dec49d82a50d3a272c5bc804108b203940de807302c604040818986879b03ec0de84c316ee2df40fb85210ae215ec603869d079a272c5bd43cd90322dbc40b82cd03122de4020845901860f32261c2a512762dea1b8c4c306e22dcc5be853100be14bc5bd89cb16f21abc2628b73029a1a52262c1bd041601ec0fd437186e22dba261cb77054a253c4a887a689771c3c4194479927616d2213c58713e2251c45389b6879b0c142c180f70b16130c24d40cf86b6033a1b8cb7b12761f6a150c2b913c106b604680930359044608b811084b72dec49d8b7b0b0e2c1a0fbc58716f624ec2da8b6f03ee272415241f78b0e2dec49d88b30b6a2dbc02f852f0a42096c0fb81bd176e202c12482a101f62de42288073120107de5b9853106e2161c5bd88b303ee114412441f78b0e2dec49d88b30f7a130c25d85b516de2c3c5b981890a5e148460386f703ee271c1e683a30d4507de5be8b6f16e62ddc3c081b703b605740fb803b09aa0bbc40e860886e31d045be41b796fa078c0f381b70d6d096e2c38b7b12761a7415241f796e6084c5be81b7863e1ff20d6c0fb041503665bb8811106a182202fcb7b0a5e146429085310b0e301c50580d701b2289418781ad00be24ec152405f89ce2ddc4e789d113961a6c5b78371059207dc03e81b70426169402f825716e60624391849305de0e345be425792761e5c3ca878d116a13845ba84510da106de0db8151098a096c21341f796de0b244378257120207dc50141ad944a282c39c893b0fb62dbc0208b770f022c2427380d70a42301c26c89cd138a06b45b9818907a626bc53c8b7514361f9c1a1881112d2249c5448479148906b649d87db16de010458484e7035913662c3893b054906b65bb87811436291c26c88bd120606b454482cd0c0d28962c389ab16f1282e2978c071416005c00a8b79060e1b7c5be4a0b8b0e24ec4e582a48f4b01d43d240a39126208a039c09f00e60fa2040c0a301020fa2145c50d16e636fc6e3828a8f6338043c78e1d0f6121c644e887086472dbc31b89cf06452806108871282bf084c1f0815e92db10f4567491d86521d9a44fcb7116de2de402088730e4521963e981da9003023430c80a302151ff643583d28a130b0c2868dc71642380c27e850905650b1e1638b7088cf2df4192846714791f461928a0a8f973f0c28588008f4f0ae44b4474796fe24ec29e474596e6077407e86b68e0f2ac454d44bd96e2) (q (ReplayFast.packedGroup 6 0xc14253831f07a51dde193876b95d21f3a3a9cb7302ce221205cc0b90ea60a1c5bb83930c42090c69b82c31a421dac5bc8b7116e600d426988b3042e1c145578a9b0e760cbc5bd476b96e22dcc01a88b3001a20fc1b98b7a8ed32dec13085e28ec30984044475d84022dd23a9c20f0d7e2df2115c0f7020e0fb2113c22b044e13623a3cdc71641173e0fa8e388727080471c8aee83bb2dec1c989d10b9d017602e87d303b90a0654d82808873129c087407f80fe10e2396ca9f16dd063e0c7820a8e532ddc41d86088b6f2df428185b68e47386c718471b8252001238acedb0b02132a389cac906851bee04180a507d118d63b986348de3273c35ac6370d691b9e41288588d7b36fc5b98b711b561af21bbc37716fd130e5ba816700ba213c48d808309851b7652388bd149a13bc26c46d3904a278a368c705097228d222ac4ef15621152367c4ef15621baa2e2caad104a275c58185c48d8b26ec62989b887931c3c3b4426d93aa0f22132c26504da020c35b433986722dfa35ec1eb056519f60268a268cc71cf433145d58baa19f235cc8a706e51ace458827e8b070bc441644a78b061284253886c878b2ddc39a83c486f30de45ba46ab913a28ba34dc7a316f9016e1778b73009a016c3af8acb0b21133e7718643099e3bc2340cb550c410f261e489ba8cb302dc4db45f996fa084c18f849b1612286c4f48af28aef2dc42fc85ff09d2136227ccb7d09f211942bb429b96fa2dcc192829a81eb03d45b8464d84c22c1a1bbc55906ed192e5bc8b0b14361c3c59d436786ce2de231ac76d13ba07b230ec2030f020c5219cca1b0671116e4c6845a8987130c0ae82128c372dc40c48b1086732c2c19c461188ee29ea302c04d022512ee55f84ba8bd7139c18385208bcf0f8408145d992261e622e9cb791396147a2e7c6050ec201fc073436380260d8c5b845c3816e2022133c26704c9133e32184cf122e3bba245c7330e250df6452837c82172dfc24584868103157404b82e90902042c04082128b832dc438a85c88b1b06dc0d740a393f2028a2a9cb7f08ca161c23d43cb96f20f2c2ff453196fe212c2e9452183121f5228cc3ab0f562dd2284c46516f90abe1578dd1050a218c6d58da917be374a153cb79008e0a9a154cb6f00860aa2155cb6f00860aaa27bc94313f503ee2ae80fa837306740dc443388662dea05ac945016907c641d81f089eb0f2450044e38df60aca137c34704dd138614e8b1a84f309e45bf44df857225b2260c4c10a1113460d086e6814f130405341bf837e1d7225fca4f16f112de0bc86d2845b08b45b7441789ea2dfa1dfc143077d081e10386c4881f17645be423b93ce08ea206cb5916ed019e0338b76871724bc25f43718cb22dfa1b2c9e116ed0d8e1a484e2838b07145b7414182822dfa1b0c63516f50d7e41d86b8868b29ac5bf415982b22dea19ccb7f0b82315429e433586e22dda084c2ef02110bd64b48b76852b0d7c3b5424586c226420afc9350c9903ce49a864a8157007400c81ec813b008c00f81ec812b158c1f240718c7215d2031cb7716f602745bc8353083e105c1a680710dba1c145bf855d00c6103c4598245116603cc20f8071013a2de41a98417069a1b740318b7b16fe1574243840f084213bc04a806309de22cc20f8071013a2de41a98417069a1b743828a4b16e22dec5b984070e622dbc0208084812b0bd43828a4b043a02542f58611065602d45be8b730aba01cc240816708fa0a540b38b710d6e02ac15f82cd049a02ec0af4295852a0ba427842f58d7e2df2122ca9b0e7a1cec5be82610d7e087404a885f15d602d207ac0410d6502ee01f84d8816b1cf415c873b04c2258a055c2ef10760992038c0710ac62df2042cb6f16e20214206820a80e301c405d80631166105c5b980f3013a2de41a9834d16fa2ddc1228b711436059c20783b70592010441f87110716021410f80b50156290427781b315361fb40f381e30e7a0ce42ef8a310f2e201c35b831f0bce21ac42f8b7a81772dbc5298b7a80e32ddc210840f01e6105c038856316f901c650d8b7d16e60ba404b829505ea040c3c683e1090201c45bd409d81e6018c5b9840f082e108445980f5052a0d143b2809705d20cd45bb809d0ac62df204ec245145e2ca450d8b71145226845be816705ea040c0ed878d014202ec3e98481013a2cc44fe433581ea2dcc210840f012e1d940798063083e105c4598b7f0aba14ec5bb809d8e0a2abc5b982e9002e182c54d8b7116fa268439d873d1452137c35f846f020608742f5809d05721634463875281eb107c07988b3082e018c4fc8b7d01ea028c5bd40f596ee158c29d8705155e2a6c39d873d065e2dea079c40f084222cc079835316f20cd45bd40f3883e105c0ff80f50e4207fc1a68b7900c62dcc07980f505362ca219acb730eca27e4411820116fd0cbe1308ad4853726845be8563065d018e5bb835116f20d941b1840f083e105c210806306ca0d8c0ff829a80c72dfc36e855d0e52134425b843b090e02542f584e100fe0edc1268247066a018a270c0950bd601fc5bf855d090e11845b983b7048e2dec34b833508aa24bc30d429585d20a5214dc8b30842105c2078b7306a22de414d8b7b02c224ec4e58395012e0ba414a8b0909c213c42b2855d0b4220e45be44f195f209c2270c93b1051) (ReplayFast.packedGroup 6 0x139c37548779f7629f47de44dd89ce137242cc559123912362468960909f2d2c26b862890672dcc3c682030e822df231ac6350ec5136e11486c909af28ac77144d391b63bc224bcb7b128614ca15bc68f1ea2250415b406580ca29421aac49706aa2dda24bc83316e90d565be84d706aa20dc1aa8351151e2df45468a8516e62b2456884db09a62fec4d08b250b6a2dbc427885900ea0c1c0b1869501ea0cec0a989d914fa125a42ccb7f161219fa427ca9105e920e619587c0906f24ec4a9837686ab0d3c1aa883689cb03f40b584e4906f080c5808a3e90670d3c1aa81ff16fa158c5b984d31342136c0b382e900ba025c13b8102905b26845b982e902ce01340ea482990322a9a302c1190c0910be5bd8261085d209e47488e30bfd207633f853d04061d02403cb75012e1d045f088368587080c17782b4823b04dc08e4253858629b46df82248497092c12980e68ffb0b3440e84ef12b11fde78b8b7b1f561fda0eac1d516e5121e2308b0b090d1f962f081ed0ec51f7659c8a090aee1f6e1d586d68faf2c843fc82428fa71d8c3fc84e28f970ba443e478f955e2d7a1fbc6b7165a0fc635b83f107ee25e21e6cb790f1e0f321f9c1db07e60fec35b470196ea1b6c380425994aa0962095c55906522c9a08ec045025604723e1c2250ec518f613085b487e72dcc0ed863d07e20fcc35b47a390ce272c2ff478f96f2219c55e46d79c1a1d8a06dc4fb01b51b3649d8b368487090c5368dbf05c51a862618afb0d4236a2354c65b0d5112d63e484b485771f1c15d46c99dfe29ba339ceff15fd18a677f86728c4f3bf457f43278fba0c9a310c7dd1dd10e061c083268bfb0e0477442bd9c5e0af22bbce2f15d90abe1578e04850b0a14702450d850a381a005c285001513d63f2862689c71f9431444c38fca380a161c2c30bf91306161850c8487090c2fe429d8b620a7222fc4c316e50f1626084e28013113c00442e585ca2dea0a5c199029508ce1198b7e877f2c6446c43758aee2dda15fc7a316e50a2e0a783be8383224c4e582610729005e00b8d2305860a2c71c80171a460b0c286828503821dd414b88170e6a181a136cd370fd613f200bce3906ea2dfc3a18ec7002e09b469b82430a1a0a140e08775078a0a5a136ce390ef207046df82ae83831b5c3e540178f1e0a1c40c845f0c420f1415f877d0fea1b24366826d136213d40e086ff002d0afe39a82be88bf0f143bf88190f861df4366845e8f871cd415f478f9a6e090c14546ff8b0e29d2310c14302d213121bacb77052e0dd21afc2871b7e0abc3c787c306be1882340cdbf055e0a1c70386d716ea38343a2835f0dfe0b7a14bcdbf055e0a1c36b8e39052e07d43c786810f851f3e222887a8d53197435447cb852e1e3c0fa46a98d520a5a3c7ce070f1d1d0e3a18dbf055d1d0e00587431c0a197416c8e38819b0d4c06647c7848614321afc243058634dc1af8d228f87381c70183088ea7286c2b547439bf22ddc71c82d90dae1d0c1458243058634dc691883b14d1148623285208e8b2dd470685990e451d0e7078b7500160eac32f46d78016381c32e46ad9a6e1fac15d46258c4a2df22a8c83b14d110f61578df90016381432e43ff80260ffa0c1cb7d043e058c0c1846f087a1e643a2445b8dae116a283c55116290ac628382b08cc319845bc4577902e2b022abc5410d5a03aa02acb7305de05ac02a42b1968e0ac2004c2ed0aae15f400444758e8615da13ac2dd04e90a8e02b82a2881b0ed443b42ff92760bfa1bac7350819075e5b9850302ce1d4c174805703ad0b9658e8ab282ab1ce443382e48297052c0aa84750bd9069e0d381bb06e90a4e5bf82930659170e2e18b6e8f573eec7de8a7f119a18d45b886a183d62dca2f7c5ef0c8507463a681d0831f2df4233818e853b0a74507463d96e625e40c481da8a1f1a8402f84650a8d10de3218a71145618f2169c43705a6143a002c5e101561dcc002475396e6015c28187528f532dbc03d83908f4f2ddc39a85d689bb0d442c384dc8f470624011801f003613ec0fb45d796ee25fa2e0cb71029e050c55f85d70b811e8622280b70ded09ee3eb827b16e91e664d084fb163d172e5bf89330b9507560eb81d48f2f119454d47779f661f2a3aec11713791aa63d881f48d43121c60383368cd711444fc88c28ccf1cf42b7426b96ea023c37d826a8bb720544128b8a89e72dbc4ef88670df2176c3a68214872721ac24d436d88de0db2193c6670cd628ac773431d9c620c7470d40b981722df2008c44d012e0c840084225858613ca05cc3930d4237e405c82431a6e08045ba82c31a463484101875d0eed02e63508e3915da0e4c1218d3704022dd41618d231c1a37e469080b904061ca435486a514721e5c1008b7516e20b24107820d1c461f0c3d5884910860894193803516e50c9e05b820b06220c9c21680d708a51e5e7168e17050e38023bbc7290d5228e23aece3915da090c69b82c31a4608047068b751a42083c1068203107e1ca435486a5050e380470b8e2d0f861eac193cb79112a2abc19346a18eba0e4c1218d3704061ca41c982c31a4620645bb44b7903218dc58e84b681c7038c08943b18ae615f45c442079222243c10383b10d410e4e4ab862107251dae3bb8b78896b2de43e384b50ed516761da89a8864f2de4193859c8f2b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc018857f12a9052654a8a1b1f963fdc15b411196de04d45bc80f316f601041da80c916de02dc2168b7d0662092c08540c980b22dbc09a8b7916f62df455a8559076a11140a480b7022210b402080c902fe11dc05a832b110a092c2a340c9888a2df42ac833505de060c064883e82930d3452f80b7043a0e8c30b86bf10c220fc04c81490f5907c612583110215077e57d8dbf0b0903ce0798b6f026a2de40208b7b16fa156435c85f7085a112c1da81c516ea077c5b7805916f61ae4079813516fa15645bc844b076a07145ba80630dc2087430b86bf01321f34120898483bf11dc0ef87810c3a042c395824a83bf2de4225856b16de01645ba80630dc2059c1da842d114e1564020835103160ae405a800110ba0cac4788aa309de162c0ef82ef0dde0b543fe80c306fe227a0e2cb6f16f21ae421685f7114e01043ba84ed107607c4508847705aa12ec05a832b11e22a8c27788b90bca030c1bf824f03890dfe210841500d60dfa25dc7750fb1125645388fd11ea2d445a987c081e72dec49780f300b22df445385f706fa0a0c42f86d908ee1c242ee879900aa0cd2243c2a90b910f2655883c8855305ec5a682a886a31b2c1a88a98889713ec22541df8ab20de40ef444b88ca0ab209acb7d026a2dec2258aaf113a15642438613166a0a8423b88f10169121e44e817f101a2a6c382853a88972dec09a8837093d001e40888350f8a001a1e4c8170e6a0f2207bc11501ee0f4a198ca1b08950bce31689350c050aae2a684c485070df414141358556286c5bd8559076a121c5578b3b1276225409a82ab14362dec43384bb16e215641da8487155e24ec44a87ed08ca0ab44e581d0826b28bc551817f11e221d409a89cb0c650ab60c484dc85572dec55781410e0a22541da83771546156424386390e1223dc47089cb119e05ec224402d805a171c15682f30555011e198804714d10d4602c89a103a90cc61988b7b16fa2dd40b380470e6216ac2fb826504c22692198c351008e1dd4407817f114e0cc45bd435196fa011c40c8b750ab6059c1a885a2889309842cf441b886e3c821f5cdc70fad0f2e0c5833486a3080c304411f91c223f408f433184ca15ba17ec8f30d063fdc3bb42658efa1cec4074047808e080c3ba874116f9077e5ba820b10c2058413281de854f190c33942a1955e11dc54d411f9de2047a0d8c555089206c214cc91f0d910a4e7678108850717dc17e413395f62ce2091c0970b5a19f4040411f9db6132a084c62109b5037671c88b481832b245558a9c808f011c5b888191551011e023889d16f6273c02c811f01ba254c06089491372114420d810905320a4a06ecb7b01ba1b1c361829905410376402804716f6273c177881900b207bc0998b7b139e18dc023811f03de0bbc40c805901ba219c55782830b3e14b4091897511ee182c45e8b7d0e0a15640db413396fe28b4099882316fa15944be8705024606dc1c640dd96f6011c08f80dd10ce2abc1e5828311ba167a141cb1d127a098423b8830823f05fc1b240dd96f6273c0f78805008e0bbc02c84e701ba297c064858706a210ec3ea8b7c81bb127c0ab893905720d92023c8a7008e2dec4a48a3e8183254c4e1404796f22dec4e7804701821aec36385af114e10b44e789ba818320645bd863700b20bbc02380dd0e5a05ec4e783eb055a17ec24a82a70e960d92023cb7b008e1b1c3618299114e0a82023c8a7008e2de45bd89cf07d60bbc02c81ef01820cc41a9834d019210841058113043e047c0bd8283055a09842fd89c3092a23dc153874b15390cc63fa8b7b118a2df2060cb7b139e07bc40c805906620304303842302fe042439d826105321f2c4e1847710ba23b430740c1939e0fac31b88190e2e0d94554872d02fe0302198cb7b0fea23145be42a1939e270c49c82a0850705ec3ad80c0823f273c40c811f0505011e0c482ef00b2011c41d8b7506622df21f5c18d030a0faa023c8a7008e2df2091c2ef011a230c2c881230645011e5bd89cf03de2de42738189103218dc02382ef00b20e3415f88c506a216943988800918b273c0f787e3049226e43628b7f16f20bbc02c838d0ab220040f186b711ee120418f822b012601ac1c188c516a5011e02080470e5923163af830681c7024c2f540dd81ba038a402c18b06c91fd6514836481832d341534049818201223e5c2b90fea25ca3cdcb7d0ab21afc24d410781ee041c1f24271914e1f045be832b08ca26ba043c0870f35022e045827704e1018611c82708053201401480610f962dca45ecb73112a2c7c0c5838d16f9201600c8b71003a201435b8b7289731c1425c84ef096120165b881b503562f5c5148b7d105a229c58f46f192762bf208fc11f0de11b2611488050d91148e1d58522916b0eac50447f78c4e1fda452cdf90fb9160e2aa854f17110b467a88f4b05c20b442c1489988a211144ed488f96de045c5ae488d8b2a3cb479a488b96fa082c35f85ed039b073419d488788a227c404b8480910b0ff452f86be8a3f2dbc2a080ef0aae010c28f47958e762a6a203c8b30d3a101c4dc46b583ce013c03745fd9d9e17f21f5c8190d690f961f28bff07d5051e3ca8b7c801f003c36d81468a233b44288453b927e24ec29d449d9e423c8c5628f1913963b1a223c4fb093904162818057088e041243ecb710312) (q (ReplayFast.packedGroup 6 0x7fe5458a9311fd077e0ff84f0838b2dec49d8b7b038a077c04b82e916fa158c0b3826685f7229c59241c58f022c3c50d86f116562c8c45380e30e6e0712179c0970ac61c04192859c839b038406f84d9036a12e40e642e796fa0ca41fe80b700ae110428185b700121afc3cd8359035a165c435838f0c0a0e6c1ce82dd076210c215bca3316090aae39b8a76855324240fb4291876a0ee433f428392861c7213dca49124109c639d8a66848318541f3884c84673b4477185ee84632dc42228b7d004608ac18f890910d6221424d4227968a268a0efca1b03bd07ee408846283bf2dd45bd8781161e1bc45958b23114e24ec39b80e3038b036456141939c4a09ec711417980460084246416f82de05c4306417782ee05e430641918032006c246418d957e0cf20c3cb7b06160bca0c2c229168a0a4a0bfcb7f0f020ce2003c00716f605ee5bf8781143608ca0b4c7a316f101564df81ec80631a8c0e8402d8cc21a32003c03104022dd45b7800716e205a4508805516fa229c2ac83b502f61bfc0168b7a82f71cd45258a2f0e0a00ba0b4cb7b000e2dc4508816900aa05ec49e8b0682f72dc45be855908ca1cd44cf817b0c2223dc17386cd127e00ba0b4c8a7000e2dc439a8055133e05ec30982a08293274c1df413585de0e3208fc6250bd5044634d886081e71f2414840c78a2e3fdc3294007800e2dea042c4650bd5001e0428031000e08045ba408596f22abc4e5889d10ce174c2ff817b005a0cbc50f832f11c21cec53d402d96f2227455785d302f6219c4e585ff11c223740168a1f089100b65bc889d155e174c0bd886713961b94016402b830e00aa003c031000e2dbc21680410459005e22583b50ab212ec0e2873b0505001e35c803116de005c0c281910792010400384e7044d001e0188b6f002e2df40638559006a001c3828a1b14a9001e5b78031002e031c01a818d0322001c5be8085041a083c35f841681c7206c55683ae81932abc4e588ce818f06140c883c916de0104116836b044d0216453893b010a2c94079401780622dbc0208017085a08b200bcb7d16de005c763811101c5005e5be803116de031c232846d002e00d458040c796fa032406384e70a41031e5b780c9006a00c45be85590082031c52a411182fe1cec32640c980622dbc00b86af069e2c0200bc11116de01040638ff71f96005c2cc8d23098234dc35687d70a1a0c742e783811eae229c10180b91d9e188442780c9143a092446e88fb11ee3bc476d8b5316a23b8c3118643105e3e643fb40c996de005c69184c11a6e1ab43eb850d063a173c1c080b91d9e18844278fcb114e010402c80c909de0da45518f991dde29cc08f8adf0fed04464538735100623dc12440c996de010411340c78ea602142778226810b286c4538aa3153623c447b83cf016901565b888170e1e2ac439a819b090d00c601885f5006206440c28b7d02221d045b7813516f200c40c68191000e064c5bd80550be62df4273852108ca229c22586af106e15641aa808516fa119410e836d0bd5021623b80c905f6087c0b182111072103a02acb7d010a30143828fcb16de04d45bc80171d8e38e469184c10d5a34dc3eb850d006206446e9818d1a9a077c18481f5070206141e48dab000e3eac0b781710c1a2dec4538dbf014e3b3c310884f018e125476d8ee30c8619cc02a837d12721f0419588f11e2e2a8c0a48c050e0a14d40798885164905267fb84ad1eae0ed4442405580622df40638775114e17cc02c82b9042227cc3cc8055066904461e48b7081932c9445f8b2b01e62c8c55280b5065623b41e989c104620c4a063cb7b127a0322042cfcb16de04d45bc80171d8e38e469184c10d5a34dc3eb850d006206446e9818d1a9a077c18481f5070206141e48dab0082001c7d58b7d02de05c4306800316f6229c2ac85f30a7636fc0538ecf0c42213c064849508ee3b6c77180c70c860df43e0867311e23c5c55184ef022200042ac853b16de0104592842d14be0212088c0f31fee05047ab84ac818f11dc5be88a70eea2dbc02c82b904222d444f98799043e1e5447b816b09ca1a6c02a81bd09de0cec2de82cd09b2031c10987a1169e21ca064cb6f026a2de400b8ec71c72348c26086ad1a6e1f5c28680310322374c0c68d4d03be0c240fa8381030a0f246d58b7d1b7e029c7678621109e229c7e5800702de05c43068b7b00b20e8c79680c9137215a478b8f5701c60924149845111f623dc79c887b1db619ec7068ee31686190c562849d056e05247fb8aa301e7166c45f403196f62c7409a803116e2205c387873510d22df40bd82a914222dd42ad80f308ee15ac232845905fe09c2079c8170efe18b430b81fb0de900c65be874100622df409a8b7916f603cc5b7811101c6229c0bf873b057209843e088ed0491038e453805904920cd422888f705de200c3af88c308ca038a018c059026a2de45bd80f316fa2dbc7638f171a4607ac69b87eb09821ab4590877503be38e4286830903ea04447ab801707020e1c4538fab043a05a41d1893d0c2e188c1558f2d054a026406c89b71b7e20bc6d589cd08a2237447d89f70cd6029c43d8ef11db60bbc76782931c1a0f2c19a82d51dc63ce45a186430cf61274562869915b21a3428b899305e20bac3418fb3029200c423288cb029a17aa018cfab1f96) (ReplayFast.packedGroup 6 0xc8c31b84a514422c74433826105ca06940d181fd140e163200bc8af11622a5c36c83648023004400b81c516fe2df40708b750b66059c3828ab10e6a029a070c0110eea205c55440a78ffe0a0445784c480ab1db43b98054802300445bd406d9e5a0382008c011038a2dfc053855d16e2005c0368b7d0b6616dc194846d0d72110414a8a16810324e426f406d8022029c00b81c516fe2dbc5be85b30b6e059c23683028023005c05386f316de206415181c516fe004404b82e9089a015c5b8832314c619f40368017014e1bcc5b7881906460ba4226805716e207145bf877514d220143d781230c2e252c4a4406d8ef6025c174855d0902020435b815b0b1201b41018861110504d650e83d8814f2dec05386b9002e07145bf80a716ea13b43ba817d026a16dc3ec82b9000209bc138417d96ea029c5bd883b0eea2dbc407873d04ca206458e89cf0c6e12dc1308631032e073c10a413596f604d435c80a6826b2dc40538b7510761dd45be81c516fe005c09a82d50d82156422083b50fd215cc2be82b510b20fc406f873b16f62dc42768b1d114e084423b885d04f6010402183190ba504d65b7877881c31a6479c862709ae19ca06fc73d15c903465578168814f005c226805716ea1dd45b881c516fe2df42db85030652156409580a70ef621644738b7b01c20d641c781270d6e201409a40a7802e2dc40e28b7f16de029c06f80d116f504d609a828e81c3229c19c40df96fa15641da829505cd03465bc8aaf10ce09b44e588271005029e5be812b0ab20ca428185b7089a015c199802b071e1afc17b8919070900a61da86b916f5005e00b8b7d0552005c3a0820304cd005e5bd8b7d002e20640538231038a2dfc31b8b1d01a2037c0688b1d002e18dc1188b7d02ce20640538b71038a2dfc2ae80290aa20cf44d2893d16a609840be821710520cd417783790ada1afc0c1829b0605037e5bc8895155e277c43384a50bfe243406f86f909e61dac50e870d0db2290c0dd879c81bf059c1da855d051a0ba404b8445040213c2014c167076a2dc42ae85ab05d2025c2228a5f0eea1f4436d81030602054c11a802903bd03460538b71046207145bf80c501a2005c0e28b7f0462029c062855116fa2dc452f82f281a32de4557889516f62df40b3855d04e2184c56a81bf066a1e6425882a105de20ec382821701fa0a6c36d845f06f2218200bcb6f01a207145bf82310aba029c2ce832b16fa2dec5b780c516e2297c1798775002e1dd417f401789da27e400b87d903fe02d2068c1c516fe08c405380c516fa2dc40318271006a0cd441d82f2818b2df40b383b516e215743e7840d05d2025c222805103c61f4442386db02060344062888b0436037c07081cd031606d2053c0a70d722dea053c231038a2dfc2ae80a70ef60cf41358b7a814f38e46d588631a6e090c2868b7103d636fc1718afb061207d414b8b6f1a461fac053832703d62dbc6df823116fa059c04b82e9114e3d5c0e28b7f0aba3fdc7e58f17070e0d343098b35134220b40ea8051040201d408186bf09a90d367638f1716f6218c69b82430a1a288c57d830903ea2dbc3f58d231f562df404b855d1db6029c76781851dc612b4321819102f208042f3428d888a025c174867d05190bfe17f873b0fb10cf63be873b06c909ae40c88a70d72273c168824903de080c3ba888705d2025c13585890426013433e887b06450c0e2a88819114e24a449e893905722a9c19a839f05de085c181820a86730d9439d82d0865f35346a581290dda1b5217fc1c10e7a1f62168c36514ca1cf4130423196ea08c43ba826685531dd4133c817155108c61188b79155e2254168881916ea1dd45bd84b7163a277c4338691096a285425787090ed108c61688b7b04622dd43ba84b716f62c7431b881906ca273c191873b0e7a065c21781a302fa2ada118c2d104ce2dd43ba80b7038a2dfc5bd8779088a1bdc58e83b516e22df42ac880506ca0a3c4e7873b0e7a0bbc13086050fbe08c415442d1865e2de46d58d2316e207ac44a82ff163e36fc5648ad116de07147fb8fcb0fd63cb45bc85811db638345ba859910c6002c32f82530a1a1d1476286650cda089457d8e1716ae28645a58f1704523ce433c8b7b0eea38e40fd8471098e34dc767862f1686133c3308f210d1a3cd416880e30afd0cbe5b88267038a2dfc5be855914be092a17fc2ff04e32de4557889516f61cf439d82610c2605a413888d50a4d0bfe5b88267038a2dfc5be855914be092e5b780b7008210b45bf822d0f52092c35f853e84cf099c5ba82ff0eea0d9217fc26706be0a1c3408dbf16e207ac6d581c516ea16647068ff71f96348c1128afb1c2e2d5c17f431d82d2236c12442ff850e2dc40f58dab1b7e348c1128afb1c2e2dbc7ab8fab16fa3b6c5bd8f170d7234dc3f5862f165e0c9c0c28387095a0a1c5b881eb1b5636fc691822515f6385c5b787eb0c5e2cbc1198b431c71061676d891f030909b65bc873d0e761932133cdab10c60a1c28687451b7e1cf439d8f571c1a2dd42cc800b0cbe2dc40f58fab16fa3b6c0e28ff71f962dec78b86b904c234dc2da82e316de348c57d87eb04da18bc5ab8b2f05be0c9c48f8185070e12b46d5828716e207ac6df86b91a6e0b8c57d873d0e7609842da8d2316de09b43f5862f165e3b6c11985e11c71))) (q (ReplayFast.packedGroup 6 0x5bc0bb87f2844f3b6c11382c484cf1a1c7d54265932e109c3da86550d19097e6fc85e10e360ac2071cf1701c5003e4ff800e84b3111437b425193de116a003c00716ed031e14980c6835320240d48888845f08bc129424f9f96142a125ca1d0cad09067cc87b2847f1c143834235885a20fc2124231889e1e0a117c7f90e8d08b60cb803284373cd40b78af480db090c3fc806c818f19d43b88237018d07fe7e180330a16065a0e6cf9d039907ee76d866d168a0e020f8cf4b05c1077e3498fc083ab0bac7da41cf91e61a120e6c8f31f69071679d8f50837f3ce433c41bb9e723d42005c00b0cbd06c6005865c834b196c32e41a39fee1a2a0cdcff70ca1065e7fb8646831b1144177858e81e703cc5be400d801a21e20c3cb0904b1032644e80c882ff15f40d84105868e041206dc0db09f905ee49e8972829708340a5415581b613d206fc2990309036e12984c2816301ec229406d85762c82003c00716f61cc4008400780222dec0038b790715001e008817f000e01b405880db16fa156c0b380b704020e4411f826881b7001c058806d14be00440bf8b7d0ab62dec198824a81632dec00880b107162de2058c06d000e297c020842d016e2dec0088b7506622df40bf80b10ae630042be836d05920e444d687a90496170c105845d0b52093c11f86bf107e153c25380d712f2097c10940b180da001c52f8041085a02dc5bd801116ea0cc45be817f06da08b40f84071870e19da023c89d0541001e0038b71008e1c142b54047808e01c45b88735102e1dd4303407196fa059c5b880070ea609e4036404796e2205c39a8b750eea181a003c06d000e00442c3817e801f17642e64007802205fc003846516f9001e0388b7b00da003c58e80db00222df427d899d0aea0cac0038155112a27c40eb833f120e2a340588a12800f011c003407180da003c5bc80df16f9003e007817f0021003e5b8817b157e2dec433870f163a003c3828a44801f2dc4387881702f62afc5bd8867163a036c036801116fa13ec0388735033617240218187126e0f0c1e0836109a21fbc523800e830f2dc455f88170e1e066c2e0801104021c3c58e8b7d09f601c455f8867063606343518727030d05ee0bd8b7b00222dfc49987810d6105ee5bc86ff00d9037e008844b02fd036e036801101b6161c0bf40db80222dd45bd80db16fe2cc42e540db80da2dec5be80db08962de4008838a81b72dd45bd80df16e21c3c40b85c100220e8c59e80da81bf01b437f8b7881b72df4232847b00d9031641d84928117242c43b822f095101b6008829f16f501760cb8b7a802f013406d401180da0dd4008817b16f500460628b7916e22df400b80110d5e037c174818908ce059c27d84650db6158c045805c818b01b40628b7b12762c1a062c06d018a028c5bd40c581be01b45858b7d002e286c06289251039047e39c84e081bf037c5bd40e39d8a2de476d85810581037e06f8b7500da047c49d81a3161e1e0439a8ab114360bec45387e701c607ec3898aa4834701b400b801112761e0437f86b0823f037c325806c81bf037c5bd806d0f02286c19640df802e037c5b8801103462df4357836d00ea047a06fcb7b01be2de403688a7101505ae44b8fbe81bf037c5bd40f384260c7c1c940df80da2de45ba81a50506037c15b8867155e06ec5bc8aaf10ce01b4587878116fa06945ba8283056e19bc14880df0ef220ec5b8801109f6005c49d85090f26284c51d84330a4a084419580010922126c0b5816301e61cfc12088c8837728ec29841a580da2c3c5b8801116fa13ec3c08017088a02dc37b8a1b0cde0afc51f8b790a12272c2fc8787122a2d020d1cb7b00da1e04008805f147d065e1da893f146d01b600b801116fe01b404b82e916fa11942ac820100ea040c13b80fa80db2dd43ba806d102e2aa20adcd230dc505263f58d370dc61f4a06cc6350bc101b65be806d00222dfc232855916e2062400b86af01b1038625183f512a903665b884e716fe2c4407a82f704a101b65bf8b7900da0ed44b7406d96fa01b45bf801108ca1564017406d80da2dea058c91512262d0452b406d80da2dfc00885870ae215ec5bc8b7d16e2025c44981670ab2004427d818912de092444383f3016101b65bf80110b0e2de47fb8b7b1e2e065c0be8d371e5a38e47628dab10c6002c7068b750b32197c16c8edb16f216043368387048614343a281f5143208a479c86791eae3e6411b814911261dd45b881eb01b2092407089f7098e3b3c38a806d1e42145c79a8f9916f2272c3c38fab12220d042bf887702b5065e5bf8b7d06522de40088b7b139613ec02b844d10ce065c1ae85b6832f1e3c5bc4183921621dc1e8417d8b0e224c1b9415b932e17a2091ce0d0c7503861218afb1b7e0b8a053c70b100d005e5be80a716de005c40c8aa8814f080c3ba8740802f00445b88b6f002e1e040538b7901c20d945858819067a211439e85de81c300445be84fb08ca0ab445387e316f5005e5be801704061dd43a0401796fe2dbc5b880a716f200445be846509f60ab419e801705a22dea053c0e10f022dbc1b2881906ae0bbc0538b7d100e2dec5b7885b094a13dc35140a791262dbc3bd80a681c32df407082030eea1d02070cb7f16de1dec4498365014f00445b8818916fa11942ac8b6f13aa20640f78b7b0bc6) (q (ReplayFast.packedGroup 6 0x5ea004cb7d16e20af45bd82c116e60db45b7877b02de048c2ac8031088a297c004873d145201e400a800110a60ae44bd809880132dbc0918f2d1e2e34842608dab04a614340088df90f6238e40fa86a91c022dc415e8b7b058202ec5b981eb16fa05bc2a98dbf044a2294193838700621dec52f80c7030a06fc76d8f991f960024165844506da15647d5880305ea2b445648815104a15fc3b882d7001a1c14294846d0d7e12c403c829d01260ff45578bd308fa12147638fbb1d9e1a0c77181f312463cd479082690c8608ec777848d1c1a0404543400d82de2df401882bd16f60b0400880bb16e62dc452f8f9902463cb478b8d21098236ac129850d1bf21ec471c81f50d5238040f58b6f0aa636fc11288a5064e0e1c3bd80c7030a06fc4018ac905ea205456888250afe1dc416b88a70f32108c76d8fcb00120b2c22285591f560034101820116020b0c3ec8e0d0f0a0c9469b81ad10d604ec026823302263c840928f350116042a006c16f16fa00c415e8b7b0582004405d8b7316e2297c7cc81231e5a3c5c69084c11b56094c2868df90f6238e40fa86a91c0207ac5b785531b7e08944528327070e1dec0638185037e200c56482f5102a2b44412857f0ee20b5c4b588a70f32107c21189cf1db63f2c00482cb088a0db42ac8fab0a7e0dc4230809108c20024222836d0ab2022c16e81e5001a0c9418685430ece1ce40258896801b082c14e800d021a08f417c40918d0607cc4918f351e4208cc094836d001a024411e8e0d1c460ab2094c8530416138404b8785064a057c70681ad10d6190c11d800302523b8c2f08ecf040e3b1a085c92305f901e60048b7114be0b2c1b685590b62082c5808079001a0ff41fb8105066e121424181da820b093412381b2818f11145be85590256140c082832910b20d1c35f81ad0f2102ee69084c11b56094c28680111bf21ec471c81f50d5205bc0918f2d1c022df415e855916e20b0478b8b7b1f5600c45b78b7303d602ec7ab89cf114e0a942f8894902ae24e44fb802f0e060ae423283db0e6e12c417a8f991f9623e46df8aad155e20540fd822503063b1c2bf8387114a031a05dcb7106da15641da8445059611ec52f80090e0611b435f85b116020a7410e8093001a0ff4453810b07ee120423e823d049a091c1958485030202d410986d1017505be1608b7b16121e3450d86f116462dbc23c82bd12762dc45be803112562dcc22589cf114e1714155415f8e722dc477783a7032205bc4af836f12f2295c52381aa82472dec3988b6e802300445b78b7b05822ddc3ba815f024500465bb801116e502462ad8443012208f4081412386fa0ae4550410996e607ac0c2810903ae048c76842c196fa029c5b9406d80da2dca15ecb7d16f62dcc4d380a6817f2dcc5be815d017e0cea15bc4fb06520d2402b844d070a0e3a156c5e104772dcc6df82b682d3246407940318062080c5bc8b6f13aa0ab45bf820116ea2ddc5bd886704762abc44e81ff099205a449582610892244446d869f166a18ac20c423b96de2ddc15e8b7b16f2219c4ea8aaf0f0e132411d42bd855a154c5be42ad96ee2df40188b7316f62dbc5bc82ad13aa080c053892b161224ec5bc878707121f9a15dc8a503d60a5a15bc1eb0f850a865bf82a10b7d00c65bb803116fe0adc3c68a3f16f50ade5b9874116f9005e00e8016855b2c0c55d86e68547025c2b181028543316c2d041299a6e02ac094427d83d62dc20ffca1f0f2900c65b78b7b04fa2de45b78b7b13be1e1c5578867142a2254018858716ee2df42ac81ff0f2a1fec46d844884fb2de44338aaf142a277c3c38b77047722540ab88710c7a236c39d861083ff2de45bd89df10ce1c1450d82a10a7e18ac230893d083107ce0d18f99114607fa0dcc73d11422a6a018cb7916de0a8c5be823b155e156c5bd886713be22540dc8b6f16f22dec4ef886704762df4151827d16f22dbc1518b7d112a07cc5bd8b79155e219c50a889513be2c2424b803083e70ed40f941b9876a1c7c38181b90ac2012e0258b7a84fb1c14150876f0a8a14ca11dcb7d05462ddc5b78b75076a1c0c5bc8b7b10ce277c13e890f122222545578a150476154c085846103a20aa63ca826084772dec11d878d16121bc4495834283e72de45bd8867155e042c230874d03e62bca018cb7916f6219c49d803085472de45b78b7716fa2abc44e89490e060a8c1bb87951536199c5bd42a393562dea0f9cb7916f6277c4338aaf0e9217fc18581f311ae123a150cb7913be287450f82111136175202ac84300a90a6600c8298800b37e46d48e0d09c62dd45b8800503a50a665ba80210dfa2f3c24442518bae16d4399872f04c105ee7908600802f006400b40d781ae082a04cc09902f500262808008840f38942c987f3040e094214bcdf91b52094c7008b7102aa0b6c50488431bf21f7450480558a32015214acf3503222bd201fc397007e1ad2147c81f0e6a0bd2146cdf9158a05e40c8848d051225dc162419383262dea141cdf90f6a2a040c987e4827737e469082250ec604ec5b741938326212445d42798b0e18f2138c2610c4509be5ab87db057909b6113868c84bf08cc79041739a6e34845b7877103763cd47908233065e0ac2094c129056104ee09d817304bd09ae5bc8867157e0d9a0eacf9f03a909a611986430bc2) (ReplayFast.packedGroup 6 0x2403a803b15ce2df45918c370aca013c571846b0e0d013e5b88b7710c228a4192846d0f0a1e7c25887370a8606b42488aad026e07240e583050226196456b82b480772ddc0128ae7136e27e4228802d16f22cc45bd8009047a019459280071d8e2b8c5958b23186e2dcc6fc8b7b02ee348c26082851a6e00243f5806d0f6238e401c81f51e2e147429783bd0a720eec7ab8edb1e5a3eac5be819b009e00ec5be404f85ee1d9435780371c1a20246df811b0dc601cc0c2810b0376145c17880690e6a013c554406996e236ac16481eb10c20b4c0d98f9914b605ac14688a30d1a0382032cae716f62c941dd800915c62df45958b23186e06f401d8b72809f12cc4ec403b96ee0db45b886e515522b244ec402d801200b405b880b16f500b65578ae716f62cc444c800915ba1a5c0ac819f1396219c0168b7105922b8c2b28a0d0fe200ec0fe84d916e500ee0048b7110ce272c3f880a316fa1aac2158b7303161bdc25e827b03ee078c18f83f90bf214d41f6402d96f6219c5718abf15ba2b9c4e581d116ee2b8c2b580090dfe202a013cf2d132e109c141802c804b2df4012850316e50096226856516fa0ca40048007049e013c0128ae7004e01d4032800916e200ec45982c900fe101c03484211122039444989b913aa2202034c00900760b24203811901e101965bc83330b6e2dca013c04f049e2dc40eb8b7d16620ca456e8ae30aca009c237853507c601945bc80930665009e1098009000e0b245be8329093603cc2558539077a14740348b79066616dc5b9402580122dc41648b7d035a0544107851b0a6e0f5c35f8027019600940da4069931601fc12a406583ae084c5be832915ba2b9c29a87e107f20562027c44d16fa0ca40b48065003a006c12781d715ba2b8c5738b2b164630dc4538b73009e1e441c78b7900d207e45bc8b7116fa017c27c852109d209020fcc72500fe229c5bb800916e20b240fc869d08160e544e1860501de27ac17785db0c1107e600480e501e207e4448416996e6093c5b881d7166215940b4420f841e002403d81ad0a3621ba0b4c5b700122df403a80350d7e0bdc0b4424f96ee1d4c5bb8b7300262dea120cb7b1396219c49888c9149907e605b800883af2df459883290012159400381d703f230dc1668aa883af2dc416482410a72075a120c329089a1d9a0fcc009000e2df459883290aca07e429c81d683f311343b341d78a3a260c0fc844d07c9057e451815f0f66075c120424780e210d411b85170d06228c094813f0483065c01941bb8f763cb40dd423d93a210b41524007800e2dca0b9caf702e60e6457a41e584d6348a0ddc23d02e206ea06fcf570cda037c0858771046e07920ddcf2d1e2e2dec3b881bb052a1b5211fc3070b4908f678b82930f76086e78b8b7b0ee206ec10d83dc84770b8c11241c5886a22340e2422f9e2e08bc5bd4177939e24ec15240d983b62bd40bc817703f603620b5cf1703b63cd40b5423392f609c41084231914e27dc124422f8ee206ec14186448327265c213819304d908b6011801b04020ba42ae8097059d0896099821d916a087206ece3901ba087636b8576840f2ddc41a88150c1107ee0bc8191051105ae78b816a83e7383c5ba83ab0015031e76d8af7018d0736706875482eb073c0e6817483cb1a0c28b88a302eb04a409f8197006505ce288841a82d705cc0ba816a83b73b6c12f41739e2e2dec4cb8a6102d73b6c132412b8f5602ee4aa80bb0d1904960b5812481c33eac5be87b3024a3efc07081de824b1a1c0b98124818f0a9c5a28100818b03145a280c6824b04ac092803283af3efc0b741d3955e127c44e81b9055106ce5b98dbf036506fe3748687025200cc0cb824102e506ce0f581d283573cd40d581c50036007c28b810d1146073c0af813f045906ae79a81c50a2e228c34381290066065c09f81730f722c4c3d941a3878a0ac4768826283370bb42af8230830313041178b7282ff2dcc3e383ea82f73f140cd41739f8a093a0b7cfc50a25057e7e1819a827f3f0c127413b9f3e3eba095cfcb0b4d04a67e581a2824b3f2c3204123969606fa085c387037d04263148674820310dc33940c7886e3c8a062c6431e4502ee31f8226806311d4018407380e60aea04cc465047d02460628b76811712fc01840798a0205fa039c06d0d4100560368dbf0b0a1a8400a8b7280970b7c0fd403983ea1aa40fd401596721fe40aa401193e21c644db400d96ee0a3a004cb7700120b045b7828e80132ddc091801116fa0af42ac8b7105822dec0188b6f02de38e405d877b16e600247ab86b90b6a273c4538d37127224f42f881ef05721e6417a896b102a20940c180150af621f427381890ae2115c09f82b7001a1194079401580122dbc1608b7b0b6a24e449e82b905ea205400889cf0be220940c189f713d61ae47ab8b7116e607ac69084c11b56094c2868df90f6238e40fa86a902de048c7968e011e2e3eac5be8fcb16a236fc47c8ac912ce08940fd857f0b2622941c38675021205cc28b82f10d0607ca006cf2d1e2e34842608dab04a614346fc87b103ea1aa40fd83870cea3b6c5b881eb16fa0af42ac8fab006225dc04688430ece01cc37d82db0d7a0fa41928121030a0fec4bc8771035e145c01c82f11f322c0434188a305463f0c706819b0ec600cc2f081970466)))) (q (q (ReplayFast.packedGroup 6 0x3cb40bc80210756043471c8a090f762bd479a89971f3205d207ac9f101e900de05e855d08a2221c4a983bd047a041c5be831f07ca049c09b87bf02ca00dc4284161941238e20a7c29f16f504ce0998b7c81b71fac69b80db01ce2d5c06f4133817a0f8410082a316e503be05e83e104020a8a032c73501820192073cd370fd60aca05ecb7316f62df407280ef0179032e5b882c9029a239205ec0cb014d01ee03d80bd01cd03b60768009029e10b40998b7a829f0a7c5bd413b8e6a0b245b840ed803a006c004803d060a2eac5bd89f1114e24bc398823d0cb203b2099c73108ba0a7a030c55d02b2053c17b819902c201842f6409192f60242019c13b00663e640ef816e804f3c5c5bd8ec51db637e4112822f0f76145c57a815f1e6a009a019c03302f502b60de80ac814304cc5b7409b81360282039c07316e101a65fd806881471c64051408586da021201dc03b16dd05ce38180e4816b2ab43694025804a06fa02ac0b500a904fe0b981da8017002c0f941298d0604a409f8033832e00ca0d5cdbf016a10f20d4cdbf016a37e41574007800e00220cbc025032d030e01280c282bf00940af40d9804a036206fc02501bd05ee012817a82530094094419f804a06aa0bac02502e906564198b7e832700941b84141804a05020c5c025082d05de012834482d7009423d4169804a29520acc025125905564258b7e829f00943904147804a0c52017c025005d04f6012853e81df24ec5bf40e594362dfa058c0ef17760392056c20b015a02c2012cb7b127604f40128b76827b2dcc0538b7c826710b40d44027932e165401340f584321144335804d00a20bdc20140eb800e002206ac0b7060a107202fcb7d0ab2017a061c55316f901ce164818908ae096a016c7050f2d004645589b901ea04cc05a8df9029e05144b88d370f8e0a140a180111e5a22ac4db89b90fd63d5c15c896b00e605140a18011115626dc22889b90d3a053c15c8b7b10562c1c061807505ea00b40758b7d0ab213ec10b807508760624020875706da15e4359885105ee01f405f8059036e03cc0ec80ff01a903ae7d581450286004445589b71372053c4b88f57057220ac58389cd00263b1c17a8f991026060c0128edb1a6e348c3f580b51c720a5c3a18df90f8e0a146d482430f620554334814f02860ae417a8a2300aa3cb478b8185021606ec11b85170d0603ac3a88dd302be05ac6df847e81d734dc3f580b5052e11440a78143057222ac3598dbf00b223dc43d8adb000a03aa039cb5111f223dc26989671b7e3eac13f817f0d4e23043d88d231d8e00542c2874316f63c5c3348055004a28641148e39021601cc3dd81bb15ea145c1788f99035504ce0538b7c81eb2de44e58b7a804b2c2401280f4805b2dc4016804113650496004807d04ba02940418618823f06040f2828681c72de42c08edb1d8a3cb450c80e302450286050898104ba1184523411b96fe16ec29e82030aca009414c40eb82d6057a049c9970b2a024a06ccedb0f76286407580d9048d044e02180410ba503d63c687e681d70a4c075822880ab37e402a40eb83f62cba070c9df0aad032e5bf8025099900e63d8803881872dfc3c6802512760a8205ac0070011015602a827d04dd027e14287b10e46027c3a340a384222b32012c025134e2dea049cdf91e5a064a03fc147001101b65be84fb08d222da035cb49084d01566fc8b5700aa09ba016cb71031200b2034c0f5060d01964ec82f480bf2dcc5be84fb08d2058c0cc88648017002c0d885991bf20a12027c0b70eb900ee03e811701d500b65b882c916f2010427380f5018608fc0d74025914e00240128b7316ee013c01d8ae316fa017c004806500ea2df4004802d16f2009456e8ae3052214ac237842d107e1c5a032cb73186e02440128009005a2de45b882cb16fa0db402082c916ee20ec027842d15ba2cc45718291186e1594360807500f21d741fb8a5f023e09ea02fc25900be0db42b58b7080bf00b45bc802515ba2cc45718291009e002403a844500be2ddc01d8ae70aca01940048b7d0592010452f820b09c22dec19287850e72150c36e81dd13362322032c56b16e1017e0048b7d0a5611bc11a404f801202dc012403b804a00b45bc86ff0011009657387bd007600b45738b310aca009402f804f16f600245be8b7916e2010416480750b6a0194205857900d22dc4232820d0bd62dca034c50f049a186c5b9406580122de45b88b7d08ca01d4032820d0bd62dca032c00916e20b244d681e116fa119403a850f0a0e0194126861b16e501965b884e7001201045be88570a82039c09e840101e606b406183250329013e5bb873515c62b9c5958b230dca2b245bd8b2513b20bd2012cae3004a15ac5bb402580d62b8c0128b3116e6013c016800916e22ddc41a806500d22a8c76d8ec71a6e36fc6d582e302fe001c6fc81eb026603743dd8e390f8e0a143d8826f14322de43a186691f3201041648f5715ce3cb47d58c3713ca26dc103857911d6134c23f807d158a0a9c5bd8f1703b605ac346810b037602d479a87b30c3e08dc31188a3024901ae571873715ce2cac59182a506262dea034c009005a2de45b88041059200ec5738b3116fa30dc2b284ef0d9e11540d789e5136e081c2bc845100fa084c18f822b00d60dea032cc370569013e5718b3116e6) (q (ReplayFast.packedGroup 6 0x3e647d58009003a006c09780ab001638340d48dbf16e6229c02880eb1bf22dec7ab82310d720a7c1248d371e5a27ac3e3817f013e1d5400a87350182200c4b388f71c72003403286a903ea348c10483b310ee16140a48593043a011a00ac0eb1bf2002c7068dbf16f61ae469b817f0eaa00743e3809f00120464453824913d60a7c79682311eae3e647d580ab03522dcc0288b711b562d0401f82e31c720eb476d821d0ec6015401c86a9123e005405a8a6502ae24e415c8b5105ea2b242ed86a50b260ecc43b80c90bc200ea023c5e101ea3b1c080848b008d00ee76380f4802b02ac0758df91a6e05fc3aa82e3043a3b6c0c88b7b08fe3c5c063813f002a08dc0cf8faa801706a46df8b73114e014400780eb1bf2001c5bd800907562df47d5855b02ce3e640258b711b52002c39a80c101321ec440187991e2e03f4568803703da06440268edb00763cb471c800d05ea1aa46918821102615fc027805100962dc4004800d006e1cd44b5842d08b9013e35c82490306036a026c04b16e22dcc0078b7d114e1cd455881670501012e5b988a716f6002401b804d16e6079c00e801b0012003c1648b7d02ce156c1008b7b00c60ed41db80d5009204f40a3804b0846200c39a804e809b0134124405196e6029c5be404f8e761cf45148261020a26943db404988da1afc4308048809700241db829b10c2053c388403b801203b401b402180121cd409d8b71145203a200ac07113da048a007c00f16f5001e5bd8007001f065451f4007800e2df2005cda916e2094c69187a6800f001c5bd8b7910ce003c5b88ab10e6a03444c489cb113a14540ff88db0891001e003812d16e5001e0078da910c62dc400a80071bf20a140d288431f321cd43da801916f60024010800b1db60a7c35c8803114e00dc7968d371f560924706824309a61c8c3aa8f1702c22d5c16f80de801700545bd829f001500864858877002a003c5b8873516f60bd441088130042003c5b88ab10e6a2dec41e82b50f161e243448a9d040a0922010c313030617c2005c007001602a40414015802a2dd4004842d016e003c5b8800d0e6a25ac01d40158012006400a400b801609dc100808f0ab2040c5b9400b90863e640078da910c62dc439a89770f6a2dec5ba8e0d001600847ab80071bf20a143918fab0d72200c453856b1a6e36fc568817304860b8c49f877b129a1d540b0896f05f63c5c69188f916ae3b1c71c806509c6012c43b80d88043003c5b883b502e615aa007c009001e2de402082c9004210b40274021801e2de400482c9017a01f4020802100322dec099808d022e01d408980ef16ea022c49c893d05722df403b826112f6087c2f882b508a22dcc0c6805110a1022e0078b7900120b2403e804116f603bc1524083889a216203bcb7b16f2002400382c9116209242288217017a01f4020808d00ea044c0778851137208340a689530249003e5bd8009155e2df400781011396227404b8b3501ca156407582c9010611dc10b880d13761b144a984510ece0c9458088f7024a0a2c0a680768107003c5bd81d280ef06f4447400f81e2043c004889500fa0b245b9812d001e080c08b80b70115003e08780e116fa02940758b73025a20ec1b680090592225450e83b50ab2088403b80b1028619243c58b5b1516020c0e1809b02e217642fa8913001e1144599890481372df41108215034e09dc151408396fa029438280eb02d62dcc096810f0ab20024164836d076a01dc03e80b10f16050c09e8461112a2dec4338aaf013621fc045825d0822020a078c89501cb2abc07281b916f616e40ff8b7302aa046a058c00900fa225450f8a1d0e0a2dec433801908ee0ae426f82170ba2198c021820b0f0a295c04d80b081c3043c5bd83b516fa11041d08858814b2abc0dc810f16f622540ff81c081072df404180a5112a0ed42ac810f16f6002437d83ef06fa0c944bd873f01172dec4338aaf0012038428f87f10e5203c4216808a821f00240468117088a02dc0878b728227002402082c9022610b4027416f9e5a2a0c3b841659e5a086a0a7c353009104b65ba82010aba0a62085c10b13da01c2062c3b1018904a62048405005d04265bb883b0ace156409e40d196f222740688b7a82032dec49e849e81eb0e042fe87bb0202042407a41279e2e037a00ac0150265044e14f8b7a81df1a744e7857881d32dc40a88b16818b160c0174097913a044a04ac429025a03a2035cf2d0cc2031479a806a809b0134077406184020ba4077805100ea025c21d8060808b3e640af8faa802f025c2ad820102ce0a8c11682e9002e021c1398213063e111c0228137087e0252083cb7706e622a404840f996ea383c29140f5846e03d207bca290e6a06d207ac965025103be22889f910f502262758af0806f2dcc5be80ef002b02f44538b7316f600540a7892f13e20e2c06189c316f21a7401b892f114e022201bc56b16e2018c020858b09de2a8c5be89a10ab6059c07a4015817a00542ae83b5006d03d633880f9070502263828b7d0ab6059c07e87990e6a03dc0444037812e11142404015817a15747968b7b150206a46df8b73114e05e407583ab040237e47ab82490d72221c69b86f312de1dec3f5809705d205fc76d8b791d8e3c5c69180f50f621d0c00a866916ae071c50c82290ee2145c17880371db6) (ReplayFast.packedGroup 6 0x112014cf99002a3d5c0d480eb1bf22ddc0038e3916e6004c6df800f004634dc0bf80390f6207d40068185021608dc45182671b52009400487eb1e5a00140ed8f3500062a0c08689970089009e5bb80070bae1ccc397827880073e6400a8f57035203ac6fc8b77000e38e45b980131b7e003c0118d3702fe00e43d881f5001a061408582371146099c0128e0d00121fac76d8f2d000602ac049800b02be1ee441783dd0a3202ea012c009002201d45bb8b73000e301c1008b7d0ab6059c15182e9010e03ea007cb73014e2df2006c00916e61fac0138b77000e2dcc0c480111c7215ec6038571001203ac6fc8075001a010427386af005200245bb800716e6003435780751b7e003c0c08d230f4e063c5ba400f96e600540f58e391b7e03ac6fc80f9044a1e9c007802480530a1c05c887d019601a40d782c70f4a0bdc0f4830f03262e24010828900fa048450483e10399009e01380a716f9009e5bb801516e238e407580231a6e0a5c1288d2280470054007c067004500365b981eb16ee001c0088e391b7e03ac6fc8b7910ce003c55f8367001a05f4013400f96f22ddc00380111c7203ac6fc800f02fa34da013c025044900460138b7913962ddc5b980070022004c5b8801d0b6d009e5bb8b73000e0044009800916e20ffc1b180cb069211cc029401196fa00540148b7316ee001c2328559005e0eec45381a112a6009c00480a70336004400a8b7300122ddc00386af16f2127a008c2f702d2061c0a5869502b2054c2a5824d04722ac4008824b00da01fc4bd83c707aa124c12480af00b6017a013c0291db638e40048f2d002a2ddc0038f99035236fc5b980eb1bf23d5c5b88dab050e07ac3d8803903ea2df423280850ab20db44538b791d8a038c0178aaf0316272c4338581143208dc4a9805d0bfe276c78b8d37122a114403082290166003c1718b411c1a06ec37b810d0a2e073c7d58026805301d4004400b83aa002c7d5402582b62dba011c95b02da041a010cb710d6e01ca00ecb7909fe002403a8057089a09141ad80cf10aa0c8439c878e803707145bd400f9b7e05fc5b88dab001d00565bb80c3000d003e5b98dbf03d608ea006cdbf023d002e3438032800f0034004800b16f22abc5bd889d0ba6010c00780070012003400d803716ea2dec0058b7910ce2abc44e89cb033a088c3a781ff0e6a145409a8232800f2dc4004807516fa15645b9815d0046001c16481510d6e03dc0168799022202fa006c00900162de45578b7b113a174c0218b7d1396219c007800d0286085c39e8515099206e459a802d16e22dcc1b6831d062205cc5be8559063a04a42be84230ae601fc404400d96e62dec0058b79113a2abc0ff8261093e11242288b7d01a2003c0038009001a141439a8b710ec20e2c48a8b41042615641da822a801b2dec0058b79113a2abc0ff8261093e11242288b7d01a2003c00380090716245446d80d3069615641da8b71168203ca005c009001e01d40078b7d0ab200240068b7105922dcc453800b02ba008407487990039002e5bd800b0d7200345b8800f16e62df41b6883f001200a400a8007042600d435f80d6801706a400780eb1bf2003414387b103562dcc0058e0d0eaa36ac6df8d3705c6015416f800900ea3e645b881eb00820b240038015021a229c5bd8b7d1f5600ec39889cf0ef63cb40f7802508da1afc430802b019a03a476d848d15060374093402596fa15645b8836d001201d4020800716f600940db820b10c206bc10b80cd09de07fc31e403b96fa06a400780eb1bf2003414387b103562dcc0058e0d0eaa36ac6df8d3705c6015416f800900ea3e645b881eb0592001c00a810d114e348c0738f1700762df42ac836d001201d40208b7b125e0a7c11e82cb00f2297c2e186bf0416129c3c2403b9e5a00ec236802480772dc45be836d1f560024020820b10c200ac06680e91db6123454180de804b2df42ac8007064a0eec3c28543026e084c010879903590076430846d0d3500360038015021a002c70681a91b7e2dcc453805101d637e45bd80090e6a03044018fab15a23e6401288a716fa003c0288b730016383439a88030ab23e6456889a10ad6287438280eb001203044ae8015000e2dec21683b502d638e400682f50afa15cc20f841308462084409857f003a20ec4fc80670122042405185f70a92010c404886d04ae193c079815d09421262012cf570d720a7c1248d371e5a27ac4b388f702fe1ec43aa8e39001a0bd403281f50d52348c41083b30292164c2bb8046803b06a46fc8dbf1a4606043d881f50d521d545be85591f562dcc0048d3702921fac03a8577064e007418f832503da084c111815d017e126443084391b520f7c7968f170652071c144847f0346089c0c281db0d1e1a340b2892303e20b5c012401d96fa12440d683d302c6084c03f8115062e09d408e401596fa00245b98051001e005400e8015001210b40288735001a25ac22e401d96e200ec51486eb029e0db416483b5085a007400d8075168202b441f86bf06de1b7a01dcb7105960ed400482f5007a2dec00487d904061e2c3c4803b134a1a94040403d816e01d452f8b410c0a1afc1d283a905860b740bb80c480772dc41b682c9085a156401e801d003601ec41f8049028204f40bb857d08461edc04a80a1049a04c404484d8802b))) (q (ReplayFast.packedGroup 4 0x2df400b8e0d0ec6029c7cc86a9064e038c11b8913121a24543f98b410bc22b7c03581cf02be3eaa002c00316f2219c00a89cb114e2ddc004800116e20b240038b73003a053412488df0061000e00488a700222ddc03a800716e600045b88189059215ec60385710082139c06580690d5e06bc16387a505ee07a4187802100fa023442080ef03de18645be4001914e2ddc39a80010022003c011801516ee001c2b88b7d0ab215ec6038b7300060afc03f836d0312009c0048075028a085c17b820b05ea09241e683250f0a1d5c22880410ece0f8c2cb827f036e21ac02c838d00de03fc1d48138800300545bb80070022003c0018b7d057e2dcc1b684fb0ab20624603800905ea09243ab875908a2174c35787a505ee0004192878512f621ac45682b480073eac0128dbf0022003c0118d37002a03ac5bb80071c7200243f580271a4600146d48e0d1bf206a40bf87b103ea2dcc00980391db600347968f991eae3c5c0c2810b046e000c00c801f0f6a210c0b785171146099c0ed8f35132e002c095815e80073c5c7d580031a461e9c00740039f3200547ab81a901d637e45bb80071c722dcc0098dbf001e008c69b817f00721ec40fa800d030a042c11b8da9004a383400487eb1e5a00140ed801b1e6a145c00188a300520434133809d0126) (q (ReplayFast.packedGroup 1 0x3b145bb8007002238e40758df90352000414387b103ea17f45bc85810f760a9c0dd851716e62dc40f58dbf1b56229c1b98d3705c615ec60380090ae2) (ReplayFast.packedGroup 0 0x5bb80bd16f6005414f800316f2272c3c380151eae00340028edb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008008000000040000400000000000010009000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008008000000040000400000000000010009000000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008008000000040000400000000000010009000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 84, 87, 100, 154, 174, 207, 219, 229, 230, 235, 250] 0x400086008008000000040000400000000000010009000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
