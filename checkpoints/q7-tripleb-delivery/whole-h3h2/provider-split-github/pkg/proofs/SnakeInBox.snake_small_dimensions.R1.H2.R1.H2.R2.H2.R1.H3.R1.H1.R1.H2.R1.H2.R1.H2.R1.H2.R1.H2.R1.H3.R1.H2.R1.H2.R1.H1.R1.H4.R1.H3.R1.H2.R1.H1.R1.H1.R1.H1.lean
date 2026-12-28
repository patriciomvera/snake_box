import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c7)) (.fork (leaf 0xee1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1de39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6a054)) (.fork (leaf 0x1e22c457831) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbf57723a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469853)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x104147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x102175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622bc56831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2c45682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xca58d240)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1141fb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1b435863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11719b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374668cb)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8a1)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x115197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ce39471863)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1822c457891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121812)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1d239c728e3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x73066)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x17626c4581b) (leaf 0x13b846))) (.fork (.fork (leaf 0x10a163) (leaf 0xc05792f0)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121dd)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc54839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x103145) (leaf 0x1161f7)) (.fork (leaf 0x1da2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcb58f240)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3184b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120890)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11f88e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1e22c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc558a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c53867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xcd593242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151c7)) (.fork (leaf 0xde1a433847) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2344580d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbfd782ee)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc758723e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x2022043f841) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f4768bd)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x108175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1822c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x17a2b45288d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11e80c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c4578ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x120810)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x108a0f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de37c678c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5a034)) (.fork (leaf 0x1822c457831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x13625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121892)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2444680d) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc7d8830e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x10116f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1622bc54831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844f821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcbd9031e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc658523e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21e434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639471863)) (.fork (leaf 0x19a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc48831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645488))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625c49883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcdd94242)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b02186cabd14ce1c52183c23b0db21844304430582621052181cac70db228fc514430186021eea0dcc1b915a207140da869c837306e40e5869c86031cf417fc73b05fb21c4435823485f71514438884885f30e7c25c42f787620bd627284ae85db23bc17642f386ea0d84178c2e905d608b2177c20b117a0bb6479823480cb019437b42e580f607c2070c0e101c608c216dcabd09ce01fc0f842d989ce12ba16bc885111208ba16ac2e705ca08b2105cac11172082c45e42d39eea3e12131c2631b590b461318daa859f098c6d442cd84c6369a165c2631b49094e1298cbc8593094c65d42c784a632e215fc253196d0af61298cb484af095c65742b184ae32b2156c25719550aae12b8ca8854f095c653425984b23242151c259191d0a7e12c8c8c853b0964645429b84b2322214cc27118610a5e1388c2e852b09c4616429384e230aa148c13d181d09a61348bfe851f09a45fe426b84d62fc213cc26b17dd096e5f0827904b62f4a146c279179d0a1655b87fc85072adc31b4135956a04d2035cab100d5010655a804084ff22441c4835e84fb1a945a686a284db0b8411642658be217cc56942639b4200046d1425d86f20d92041c5a501062af212ccc850476321a12bcca3194a04ce3198abd02662b1212acc9315fe3252129ccb1047e32ca06cc0d918b5002e0058c6b18b60954005826104e231ac1298c211862310c0058c6d1896315212acc3515f230da129cc5b182e2bb460c400b84fa095c1388c3304c230941368c1504d23014132825504b20974131825300163e0c7c08b948017002c5d1425384a62ec2131c2631775097612e8bc884b309645ec425584aa2fa2132c26517ed095e1388261027a09a41358c47189230dc6188c21184630646088bff17e209fc12d825717a22f4c5e68bc1027e2efa13fcbe10ba62f7213ecc4b18b109e613c8bbd046e2efa13cc257178109c6613823d1851098609e826d182504f6138827904c2096c12b8be317ca2f745e88bd3179a2f0409e8bbe84f309ac5f9427184d23002136c26d04d609945fa426d84d2300a135cbeb00062fb2134cbf904722fea132c25504c22f9a12ac25904aa2f5a12cc25d04b22f1a12ec26304ba2ee2131c26304ca3e047bf8b9284cb002c5d0426384a62eba130c25504b62f5212ac25904aa2f1212cc25d04b22eda12ec25d04c23dfc7be8b9084c3002c5cf425d84a62eb212dc25504ae2f0a12ac25904aa2ed212cc25904b63df47bd8b8e84b7002c5ce425984a62eaa12bc2551766095c12c8f791eee2e2a12cc00b1731095e1298ba684ab095412b8f7b1ef22e3212bc00b173509565d48253956a2e92005cab1172d00260048b47001509460048b450015093e0048b43001509360048b410015092e0048b390015001e0048b1d001500160028ae3000d08fe0028ae1000d08f60028adf000d000e0028add000d00060008adb000508ee0008ad9000508e60008ad7000508de0008ad5000508d655b8ab3159d08c655a8ab1159908be5598ab7159508b65588ab5159108ae550800a84472a7c00542219532002a10fca8b0015087653d800a843727e4005421993ea002a10bc9f300150856496800a8427249400542119032001a107c817000d083640a8006841720440034209901a001a103c80b000d07f6404800683f7201c00341ef8f92000a0f6c7c7000507ae3e2800283d31ef400141e38f72002a0f0c7b30015077e326800683b3192c00341d78c92001a0eac647000d074e322800683a3190c00341cf8c82001a0e6c63f000d06be31e8006835b18ec00341ab8c0e000a0d4c6010005069e2fe8002834b17ec00141a38b7a001a0d0c5bb000d067e2dc8006833b16dc003419b8b6a001a0ccc5b3000d065e2d88006830b16bc003417f8b5a001a0b9c5ab000d05c62c1800282df15fc00141698afa000a0b3c57b0005057e2bc800282bb15d4003415b8ae6001a0abc571000d05462b78006829715b400341498ad6001a0a3c567000d05162b280068287158c00341418a6e000a09fc535000504f629980028277001c2988004826f001c2978004824b001c29680048243001c2958004823f001c2948004823b001c29380048237000c2928000821b000c29180008217000c29080008213000c28f8000820f000c28e8000820b000c28d80008207002428b800a8203140400440ff89fe002207ec4fd001103ee14e800481bb0a6c00240c985320012063c2970009030614a800481770a4c00240b984ba000205bc25b000102ce1288008815f093400440ab84960022053c14b0009028e0a48004813b051c0024099828a001204bc143000902560a08004812704fc0024091821a0002047c10b00010236083800081170414000408982060002043c1010001021604b800480db0254002406981220012033c08f0009018e046800480bb022c002405b8112001202cc0870009015e042800480ab0174000405380b60002027c0590001013602b8000809701540004049809e0012023c04d000901160258004805f01240024027808e0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15da125c24b1261165611d810e8737092c1cd45918472017a065c0cb1571035606a8ab8819b033455c40cf819e2ae2069c0d3157100a611b802887f30fe456143f587ea2b0a1f9c3f315850fde1fb8ac2882f105c562441f883e2b1220ec41d1589106e20d8ac480a3000c028458d847618220fac1f5157907de0fb8abc83e707cc55e41f983f22af22c4c961158516164b18ac28b072594561458184a22a5a2bfca2b158d15f65178ac68af7289c56345798ef62afa2bac6f7157515ce4ad8ac28ae328c4563456f945a2b1a2b1ca29158d12c62588ac68a2308e42c244338efa2afa216c777157d0d0e3b98abe853f00242884295885a10cc568426b957a1c941a140a1853e028463c8c7b18e231bc6258ab901d2316c62f8c4f04d630d40568c3681430a5462d85631572312c627826b186a028461b413d957e1dd45b38778816b2b142778ac5026204f2058c0b5016208b22b6c37906c515ae67986b119e90cce1998ac287530ea4116453d846e207c2ae853c8ad32ae404f80e7019d159e47f890715a5145e28b8bde852b0a54631444188823d222b2c4411e8d158e14a8c648a0b141460545018a02306a2a9c15902c209b22a8cac10fc2244445c454f9576163c2a5cabb0e4e1bea2a4cac106f2151e3f088c0858b385c1628e188a87351c3958d488a7711bc243839d08c114e673488f51cd514de6a387311a9114d64258035157114ce2af89e30d3514c63d085530d4914be35f81c9046a14b6002823084b3361c12c8d848a5735546ab8d471a9234ec58c8d328a53385c4398e188a4f24045694525810601fc291c715157914861af8af506d1147e3d08772890f121c562451d8262107228dc48505e914662c7891109f70bf427d8234894f04bc3cd8abc892328e451a8ad28833162c56042f588c22c9c22c429791e223b45694291910e222c138c2f5158d098655e85a3061909663d28abe84af168c2ef425591ea2b02129c419158904f624884a681b308dc29e40bd95761bfc5ad86fa816f024405b822c8017095428c825304ae09a46508259052e0a44005813d04c209c46408c6f190630d462580d9186a31bc60380bd157103666078c2301b230dc63885cb183103666188c1f185e311462a80d918cd0a461488c3f1896314a14bcc4b052e3154634800b190514660b18cca84ab337466d851904aa333228cc269193a0ac416482a382c63322134c2a30a320a546348269052e315a28ccc7f052a318c62d8c7d18e22bec637429584d2312c629426b84b630ea134c25b0522310212dc2950a32146c134826b0a2e096a28dc505181914662808c1c8a2f2f6c2b08bdc8a2b364c0038d948a27374c0028dd48a1f37844108de28a173a844908ea2893b12745618f1b13a63c6224ecf1908e23c6a220c4411e8a12747a1444188822b1a284cf6504a23d9a14ccf6d00123dba14bc291188a0a64280826118410a4614b85090a0a0a42284c501183d14166038abb18120c5a0b1ccbf02c63302281cdc7158a0a2c6e241f183e22af2280cc170106306227fce111c4a389c70b8e191c162cb470144fd8fbe230227dc7db109913e6487890d15a50a96393872505f9099e00082a504cd13de2aa823484cf099c12f44f58dfa2aea279cac30fbe2594104820f10c113b631c8923100513a655d8a3f0df1138677c84311df5137655d81cd035a1be20aecabb02ba08d40e881d70df1134634f81af02ba08d2265c19703421782264c4c10e7a0cea263c8b71581131637a8aba8987072c56841af8d3606bc34f44c18e821d1417e44bd8f5218ac34d44b59a8e35243a48aba896739a47358909158109b616e826c893b131424e8ac2895712cc56344a98f42177a060c32501820caa253c2890829127e0d681d10d3912765278aba893311d40ac845a892f04bc0f84495884e10a4118448f877e0ef4116448b88d211cc56844899102220c11a447f8bc605fc2ef447d91722b02235c95d1585119e482890b0469117e4828901121608d435c8ad288af2b0c214811707e9114e2308b2b08b511465618429022e0fda224c41f160610620a6c23f0852045c0e0814c88870a041a28326840b351c1028d4888833d0c7a28a41158110fe55f879d0dc61de221eccf91a1d00ae0158ab88843165c38d4413969617a2208cabf0ca61df2206c3b109061162205c8c1158110261d88407890a1162202c62b0e290dbe52b836e87e3195c309860887df116459d845c87d73cb41268f2e87d32a0455143e7846a0f4e3ed88c0879b295c530833a879728ac5b88a30879338ec72843c79d5e092c75843999e9e0e621e2c7e115850f0e16f835e87830ec425743ab8e3e2af21bdc37b1eb10e661bd8f56872f2b441c8c24d07210e4e77c842b1df50e46233842308f6127a1c6c9ef08b10dfe4348b4d10cd0df64228b7f10850dee7a9824f1ea90dce414883710c50d3644a834c86e31ddc5b8877c86df29845694351966a0d821a7c62b045d0d36449822e86872af438f8b6f0e2d0cf634d8b630d390cee436886f15a50ce640e83378fe2217a0ffcd4703fe352219ac86116fe217a18ec9d113ae0c7456143338fc228ec4ae42ef85de2b02191c41b164610720f7c1ef045d0c863718ac6863f093c281431d873a117a18cc23505fa1fa443343178b222b02189c485090e1a6a188c065147e) (ReplayFast.packedGroup 6 0x36239ac1dd03b61a82399cabd0b8a16e4312859705f91cc630d89c90ae51cbe14588e506491cb655c803101ea033a38fc48708b91c760c78afd0329101e0aa84068e37121c241885e81f303e407b8ad08e33293455d47178cbe197411747158cc2116a389c15904591c3604180810bbd1c2e3e987e70b650dae1c4809f06d51abe4f186af0d3d07f642f886303fa134232bc6590cae08ba384c54101b11c16096859489272b1409884ef016a219c431828b09261052381cac3149a1f842d846ff9586160c2c287dd0c3608d237ec2a505fa1bee30d85ba8df31f5c2d946f79582163c2de81a30b491bd61db839d07622b0c51e85628ddf116c587846287530e9c1d446eb8106167c19446db805a02a40a980288d9f0a1c12f40898112021c25746cb958e139c25786c583ba076c11646c3845216b2095c12b0b290ee61dd83b904591ac60c58b07031906ce0d981b7046111262248ac48d4f170428846a392222b02350c2b9057608b2347c93b127a08ba346c93b0d0f1fc42d946839cf2397471f8e488cf32afc32987850af119ae33c866b0af119fe56284ef025e1052313ced31dd10b3e7618e97059d188e7378e828c3f391472f46199c8a3962305ce1d1c65096612c8e068c1337cc703450f9be63832165c2cb0a1d181e6a68d628c0b35346b44603888e34da300cd211a6d14be6908d3c857b0af4687416382c633a228accd119d1144e0b18ce28a13334467145078a06189c73845038a06188c72d45038a06187c7234503855a186471a42ad8526145470f429384b2144c70442598a060a4c15682591b6d140e2818df48527141c149860b1af5141e24e86091ac9127624d86071a9d126e22386051a71111e22386031a45111e15e86011a210af615382bd19f50a9e0b182a719c9058e14d816319a5110635b81c10a5d0fc655f865f0f42170c3b94395847624f437483f084932a1c3ff406f849201ba1aac39506a909de24d82768087126c021428d8a0e111a12dc25b18be0a342848c768537096c14d849d18c10fae1f584408c5318a4220462f87d618ba33ec6290c5d19d677b8f088cdb3bd478446699dee3c1a333cef51e0d19967658ee08cc73b2c76f465b9d1a140232ace671cf9193e7328e7c8c9b399c73d464b9cca39ea324ce3b1ca5191e71e8e508c8b384c71446439c2a38a2320ce151c5518fe1668dfe84c735bc131463d9ae2098a31dcd451ab118e66a18d588c6f35146ad46359a2e34b2005c00b1a0d18ce0058d0484b718cc12d8c3c8c6730e462842999eba0a62164cf5b05310ac67ae8f6085473d6c7b040a1814233b2147c0a119d5002e050800b19e109a61478cd4814318cc15182c9056202841348c9e8c670a3c66c4631851e335a14ccf5f05310dee7a8837a88833d04220462f9e7e11022b2cf3d0ac918b679d856487d73c5c1f546299e2a0faa28bcf130a2d142e78885168a0b3c3428245019d3e1402168ce9d05a10f1e74d83c70a163aa21e3c3c71d6d189e72b86239c86187e71886199c36145670285138a0637c2166cdc105990b1e6de82c6857f36e415f450f9b6a0ab2281c2590a1e144c6d985031b91144e2898dd68a1f143c6f242639b06098a155cd8105550a766be829c859735e414942598c160b2c28a8d7704b2362228ac5151b2d182e6b086099a96181e69a86059a3e180e686860199ee0af667082a782c6333a14dcc750519058e2848163057a0a9c64b8c730535058e0b18cc28a13317424ecc39189909e65e6827885a72f2c13c429985a60a642848f6a85330a647b942d385a612742848f68893b0a647b843eb87d63cac24e8f2087d70fac79a45178a2e3ca424e8f1e8a2f0fac79945058a0a3c9c24e8f1c8a0b0fac79845018a02142c7564501878e3aea168c2d10a163aaa168c3c71d710b3e167850b1d4d0b3e1e38eb4859b0b3416785031ba10b3e2898dde859b143c6f642c7858e0b342818dce859b144c6ee42c78a1e37aa15fc2bf058e140c6e642c78a26376a15fc50f1bd10ab615682bf0a06372a15fc5131bb10ab62878de684c7098c15682591b210ab628a8d9e85570b4415582591b1d0aae28a8d9c853b0b3c14e82591b190a7628a8d9a85270b3414982591b150a4e28a8d98851f0a3c16380a119360ab2147c163198d0a3614682bf05560a7464c428d82c6331213cc2930a0214141478279051a145a2ffc61f157517f601a8ab8876f0edc56245fb9e46121c79244ed927a185436c858c88bf242422f428382660a2c14184ed05090c0600387810601043e11d81650256043a293ce691cd612cc29345f3958228ec2a444fd958223f427e43e992420d921d1c23b0746044c087405f847201fc02f400980120fa22f8c92107850bde17b8ac68bb71adc0e08c7118de17bc29780ef15710cb61958b230659175603480570651174e02c806d065117461978aeb0651172655d86ff169e1bf22e3c7ad001227b448f8aa286e30dc455f44af895e2b1a25bc4b7158d105620a8ac48b8b1c7455e45bf8e322af22dec6fb157516ee37c8aba8b731c6c55e45b78e2e2af22dac0070f7516ce00087cc849b093450045b192be2b0a2d7c24f14f91436002881a84a3094428640d181a22ae22d6c779157d16ae3ba8abe8b5322fc56045a791762b0209ac1330269097e000825e8b4b22f456045778006))) (q (q (ReplayFast.packedGroup 6 0x2142493cabf0f3619e2492cabb022a044c492478995721e2401880ce924b15d451e8ac2924704640c8491b8f0a1e240c74917824605642ca43fb822e10a41fd4119823217fc56149158a5238823ccc84d02a2083411a4063819a018c06746ab8f321aaa0e0ccf319ea07040e48230922702041924095831a02540c748fb8bc62d442f348918266094a43ac55f0bc51c2607280e715a103ee07d82308537096c14d887518b519662e186590ab61c223e2c23f04691de634786f88bf713ac45385b28a27278c43787ce857b17ec7798675116e1de213cc88b19be2ae413c8c4b0a2610f443f82bc8eff17ec3e288911c4e38e4710877e8f9317ec3e448f98bf61de2314c5fb0c51196e3e2865a859f22443e282ce8a0b17ec28243c78f8a0f1a318c88b0c610b2e3e182ca857f1f0c15f42c78f860b1a31fc7c30c7d0a3e445828e84d3222c13441639106222c0b140a191160282149c88b0f86220c14942599106222c3e182588c07222c44186028937222c441849a8a07220c3e1888b0a050ab6441888b0f860ab471948f79106222c289449d9106222c24e8d6291db222c44182bc854f222c44182a68537222c441829a84b7222c441825a888f222c44184471a7918d600586348cfb17ec33e43eb8bf60faa317c5fb0c5d145e2fd85168a1717ec285466591221992331c8910cc50b463e282d08a031f14747850091d7224476347e391223b22275c7e3158109162758481071e091414f48e99572038c01880d491c704bc2ca48e1831a00bc0c9451f8a3e2afa46ec39d1589236e560822f11821f5423e48d78a56346c69247438e8e1d0c11a428b85162b12069c0d315ca0342469c5a716e61692460c88d111e08ba45fc48d02d611621a3c33f068e2b4245ec317157522ee55e84ef026207ca45cc7a10d4922de7828ee51dd922d677c887d1df522ce22d8b3f08b922c67058def1bed22ae1bd862d073222022dbc5b716d2148a454c92107d20da405286a0914f207440f822e914b2ae416e8b350e7615b2451c43b15892286154889586ea0d461a883628c672b0c51d87d908d5002e4458633001606ec66f400b851e002a448cebd076e3afa445cc931116324c08c8c9491172b0c2ff8c94910709e455c47c38f862b02440cf63053116a62d48ac090ff15ac6664171958a0a240b7c483082900de0b8816f0bbd00ae01b802b005121f64e489c7046921ee55d8abd0e4e152c0b985b890f321940d782fc90ef020c2d183288e631cc4561487598e203a4637485d9586186c428c7d708d5059e0b3813f045d1ef63de8ac08b37166c55e403d807a213e0168028828f051c0ab85e08dff2b0c11a86ff0fba083c426484795862aec30d85bb03be16c23b6cabd0b2e1db2422c48508c91bee55d87250df520ee55d87250c3613d241cc9d308e22b0a0e9c57503a616f241ac1cd0d3901ce24a832280c301cc030483389ae20c625d84b88bdb17b42f58ad2904b11bc22d48238566206e1c2852090330234350478f85fa1e3c11a46a98d52189413e47bb85fa1eea3bfce371c9e39843bf4817826609f23dcc7b91099205624388628f9b21c43e6481389ca12e2038c07100c120460cc8421101f06140cf85e08ff72b1427787fa901b28fc2de480b8d5208d2355c6ab0d3d1f463e885b28ff70a2c3fd4199833205cc2f0480995761c9c2c784208f1b2aec3c687230b91201e72e8e7288432aec2dd8b570b790f8655e82fd054a108212dcc4b04b50b4e1f0841c84f30b4c01a8278900b37dc705402781a203342e980270461200e77c89c91df506ee67981bb19e92006734834b1cd51ffe018871c8ffb3b5c77647fb8eee094a3fccabb15821f942c784e884e72b043f18ab104e51fde15182c88feb33cc35f8cf48fe7347469247ef892a107a135c26b15791fb6099828b08491fae73484671cd51f960d1819b0b491f7e55e86250756075c34e419d8816067423e426b8c4a09aa26dc7d50b65109656284db084a094a157c2b5055e08b23e9c46f15861f844e981508f9f218c5bc88648aab155443147cd8a8a275c3b747cb99e61adc67a47c9958a3b941c986671de23c0c3bc47c781c2034a3e2ce910d463a4a3e1cdaf0fc636c23bbc4250eed1f063f089668f7f351c3a18d488eff1954341865b1d12198c168877e8f5f1c8c3d747bd8fb62134106840a8f7708d427d87db0f732d2442547b79242157c43143d3920a0f4a3dac31701991ece6388c6f01de03d411847b18b1a08ba3d7c72915a51eb67308e7680c301842c847ab8906118a36dc03f0db51e9e0a481430bc11e9617e82350fd221a23c7c7dd10911dfe3338ec90ef21df676d877b9de23c0a1c5c38b0a411de633e850b06f618b4151839905911dde2118ad08eeb1c9c11a4773826610523b8cd251a751dbe4238b73109114462c585108edb1c9c2dc476b8b1e230a3b4c1ad0b911d9e2a0822e8b371c9c2cd85b88ec724742d1855f0bbd1d8623581d50b051d7e29f80d88ebb2af431287250b891d6e0ef81cf0b890f9e3f08151908a054442642ef95820bbc176858f07cd16a617682350fb616a2229c46f08a51d6656087e1149a11f23abc58b0b751d4e5288ac08e9b15d40cd84f48e971c341924745958229342a847418f0a104239ec4af09ce2af239dc0a5015208b20fbc1f5160207da39bc22f0e2e) (ReplayFast.packedGroup 6 0x100425b42ff89920bfc19d44b1958e12dc58b84b08eeb1c943ba459582261652523c1190ae90ab61c483c28527289c4c589f90526182c4ad82ac915728ac31788aa948b269c11e887c94871b443a04a41800e2b4251cc9a7082d28d627789929463185437e4a2f8abe11fc0fe454d8a9a1d7a302c605053911e6099869a806700cc23c4a2d958e28f44b94479822611e40c643e58e720f943f0858292b7256c7014a2b958a3d2c2788f4c94533504295472b8e56080c55e412b822604aa513cd090dae342a377c4750ddd235e55e8d331a7e235a255cac705be139c56384ab095d011602282309437252c778471382c21c4a509c607059528066a382011a9127fe1018d1b1a9234942d049fd98e231bc2fc85f715a527ee41c845c85370a6c4fccc35015a30da4fbcd271a76268236bc6d7157d27d646e8e0e93e7027c1b249f1845a01fc19244ab967a12aa368c6d10da608ba4f7cac106c60d7c48882e3081527ae23a845c93d305940b582f092f705840ac82f080ef01dc4bd47c5868a24143e249e7806a00cc425491389de244a4f2c28b10c925fe14e8d511acd25ee1a5832c8a97125444843a38a9625ea155c12f07450a763f1829c84c71f8c31b8d4104c6355431f8d6b0c8a0aac1e488dd0c96383c4af8e250cce38e44bf88f885971f8c16549e18fc60aaa31ec7e30c79277e3f1826285271f8c14942598fc60962156c7e305592776144837e93af2b0451f847c93a7073c34e49c98266105a4dcc4ef00f20ca23e2c7c5046120562418814936f0cac1948921051621a24dac62b09d90176197805d0649191e5638a3f110e15fa102cdf71c2213fc3208e390c8e39343258e6112be39dc333896b040a23e2440ce491cc619544af86670cfa0dec44083990c5a142c7818ef1129625ac4d9ce770d0626c629c8e548fe7355429585430fe526be55d82a50b9126b640087eb000612524d5cac70dc62a04530856e93530bf427d85450edd269e21c88a304611d0e3a18aba934b1efc55d49a38abe1e840d749a19aa6346c300499f9d9a3b5a49ac4750e2922be45189348ec71ea43b148ad915e22b42b9499d915e22b423547ab8f562c2c20645a9824204dc2d446dd9576162c36e85749337155c356869e926b10e449a416f958a05bc24189998126107a4cbc59f0bbd05be0b78ac4932b041c08586510c2618ac4c44993958a04c44a149918f021e4c2bc46d98db21b7411744899c2e122470c498f81020e2419247e39aea08a46b940a18fc602844c68ce681430284680498d99e633d45898cde931738bc1718e2c93131a3c3d849878e2a2afa2f7c5ef0bea08d24c2cabf0f3619841a14305958a139418247ab87621eaa01ec1610079161656185b116ea161236bc6d71575260e2e085c3045d0ee6009800f158a0ee42728981825e094a4bfce4d1e0639847788e7712d6252a4becccd0a2a33f467f81bb19be14224bdc1d3046925e61e3874b9ce639d429c8e550c3118ee3ce83428c6f18ec31b8d471a9234fc6998b191a611bf65618a3d08d515c6563856316de15c2017cac307ea064c0c6802f09291996273874a8cc71bf455d465b8cb61992280c5010cc90afe2808662853b0a7415f428f851e34023f1c0a11a0519963f18664859b1f8c76e42c7858e1f0c1668e00922f0b1c6fe48dd858e37ea168ce8b05a11af656087eb0d7a1ae4293422984522ae23bcc10d0ef1234e1da8ac48def1bdc55d409b8222245a01ec09b0079224e4f788dd08c51ede1c287b68e5f13c439747418e822afa39ec6d5158e1b5c363873c8d1b224c34646a78da6162c353451d890e118a267cac509ca1472266c7390999054e39c84ce807700ec0a94705876a1c122c9c8d315810e861d082dd050e099a2c3c6d30b26161c353426f89d62ac4137406b917a01aa28ac6310a2916de2db8abc92ef28fc2b7497587660ed411649738daa158a4b8c1490469097e247825e92df28ec563496d8d1e15fa4b5ce8905a125a62af869a92c318ac364896092cb1e6c0fe4963910e2b1a4b0c6150b190ebe5258580875b0eb41d7822c81e72aec0798574815b02b455c495f8cb6198a0a9c09b02a6213a4aec2a711da10f40dd8cde91d739cc1e3c8eb1d0e0f1a405c9bf1df507de0fb8abc8dc31ab440546df8dc21b7c11740218042007c3d98ab8916f3b3476b8ef30cea19f41bd8881073218b445b850a92b7385c5968e188c47188c167477d957e194c3cd85788ea7157c43145bf8b722d742df47398ea62aea069c0d3157103ce5b484c481db1ddc07680f309291b9e55e8d310a86168669d8d508a6f2b14242841b1646250214dcab918960a6a102c7e30ef907fe10281ff15a1031e20a80c708390c3655e85a10dce0c3214acd471a9214dc39c8ad281cf0394073829501c114ae6ab852b1a6234ea1fec3fd07fe0c924acc3b30d9d125e55e84ef092d255e6a387431a91071e0e181c715a1254e03e859092a339dc7818e891de20b444a5c7e31db525163c389cf0b01250e5628485082925065628485083910e621c8ac48e0b0594382493f8062246a2ffcac30bfe15ca2e8c28b0ba1045608981150b6124e63ce8522926f0204195493590fa000c11849338daa28fc519493180060d14118492f947e15d2496c039046124ae51e8a3292532af40fc8ae903e92146561822f0d1e)) (q (ReplayFast.packedGroup 6 0x277c163463f8c7a18fa1bdc9df0c7d0ac61bd82b085470dec15145e58bca1922528c5e51c9d293e2f28e4c851f0a3c52840a1814229424f0cd6d13c1203667f8a4e89e313c456243179576164418b880d15811b6636c8ac68c7718ec55f429385262afa3f2c7e515812b765708abe950b2bbc56049f993f22b0251aca8515811a1e44286868ef328d456243e590720f921e2c475107211bc1e2837c8bf7043408d85fa8cb304243bc432386462b12260c81f0cb1026e1da809a836f130456040518062038c0db803900a10b2e58082ca93ef1e0419d42059a66235c4fb8d6b1ace2784102493998e231bc56e87b28ed307343b4449d957a168c49c43ad893a0b2a175cd5d151904ae175812a83f307c402d81f882570bc41d6812a960f0b7c3794ae18f361b1c1a14a779aa21812534cae113ed16a653b85a8896b351c6a484b514d11dee333877a960710f42974b019a3612724a7c5590d351b6636c86468733252c76b8ef11dda3c0c77f850b073125364a6894e95cb048c1294a419106290429343d187a20f640c8c19315ca064257fc75d07c125f64be8a4e94a7388c5294afd8e8a1bca57dc6a70b0e020c27b49b795f62aea27bc2fd10d226dc14583250b26248448284f710c52bee30d857303be16ea57cc0e115ef22f406947c98eee1f22570cae11aa10a16145828495e725ac1e3850105792aae140823093ff1d141b247c98f920fca2edc43d000a27fc0e04565887a176c67a43f998e231bc55587b287330fac282837b0aca0ac41cc829887e72b0c1fc8afd07e52bc60e3823095df163c485859295db1ce423e447788ee12fc1bb822704a118ee4c1863a95d716743534ae98fb621ac4254ae78676218a571ca3f158d2a4e2948a9295c3150c69945db999a176a56ec0050bdd298e38e819504030464235414f9a8e35241008a628257053c09549f3871224da05bcac705be12ac36581dd016d14b66998d5113422b744ab42039a8e35244ab8203040214b2379c38913e5169637886f30b492b7e1668ef08c0f0b2c54a8aa10c0d099e1d6826695bb1fd421e4915922a294a56dce0b11292b663ce8ad7815a0d0a553c389154d2b567348e6b133f0d041a48ad08eff380c294877e841f083c4cf4acf81e203b22edc43d0a0e176c67944018806100421480fa959739745654acd9cee39244b58e5d0a022b2e47582bc959335ac4f04ab79df2269c77d47c586961f1255ac5670d6d2ace67e8a4e93e309b44f84ab19262188a3e1cecd1caa398432a895f158639243418e5d12d63b343e1894b1df23bec40188b708762abe49888ea85cf0b9c5534aad888233d244ace2114a50a861508894955708fc2f7429d85be206a102c8dd053a0812554ce691cd629741a48341038d2a9e03e83248fef3b5c4b58eed12963bfc77885051e06142c3fb49538162254a548ce250c9617944af8e4d0cce39845484aa5887a349a551c7a112d12a8621e8600953f39a473588010f892a762b283988f8b242c3e2447988f207d254dc3c71bee39cc7058a999cba2a5e7108a531c9127e651d89f8952b33cc67a81c1047a1ada549ce551a7e1fcc6b589e111ba34ec6a886431c1e359c712829d0bca37dc324877f9c161dfa548c95111f12a3e7768e491dae39744754a8d9ace0a72545c43d1a4e34ea07dc32f00ba03ea455c50b1155135e26b8101065d1dee3bd88f8929f253c2054a8985160c92543c2ed0f4a08d417e8b790fb61432354c79b0d512a163f08a3b03392a0e77c8a451df529f604f88a094f70a2c4484a798aae1a7a260ce4b1cba1d2c71f40d9930608bc2ad80d88257076c09542ff89820bfa149c9830525167e11782c58b3e1a9a149c7a10a3e2dac216425984b20a4c30582c51bdd29de5a782ee94eb0ddc5684a738c12182a538c20703f6102a3f2cabb0b1e1f942104a6f91e6164a4b9cac7147e25ca536cd470e563522281c2cf0a06395429c86228fa31f9c3e8436b85be0dd41b54a478c5616321fac3f907ea1ce452342d985be0b62534c73f15a529963f084c681e72aec526861d01e5289e66f88f7144d1f662ae80d88d0f1f643434a638e5608c23fbc3eb0aca1fda52ec801046228ae73483451cd5289e21e887f0a0d24c67348e6b100224c43f549f98fc211f24cfc20910d11ade35b86bf0469262e3ec868c906b351c6a84145828a055c34f44c5893e13140ebc1d710692576136835e9063246456944d989b220c2445c2590c15220e73483411cd522062af84bc90d321945a588688fef0dec1cc87f68fc7052c34e462d8c5a0e623e4c4bb097e2b422b0c2df104501062b08040840b262c51582048f8728ac44042bd94560b3415e87c9133d141e51389f912b90b3e4c589f9144e1f8c16787c31106222c2838e8284c7262c5158262916f28ac45b4a5994560af23bfc98b14561dfa13cc9f9144e09e247cca2b11f1182e4c5860a8c93262c32443c993160f220b1c9f902c509664fc8a2704b1180e4fc8a270c05126e4fc8a270935140e4c58a2713f21f8c28148f793f223da24ec9f9144e1272476c9f9144e23b2153c9f9054d096e4fc825a887b289c21e4447944e27e42234635944e18d2005ca270016345c697437b94560dea1ccca2b0731294e4c58e3694a3289c68a4a4f944e344a2f2c98b1c71104e20985e4949708ec17844c987f2) (ReplayFast.packedGroup 6 0x395462586b48d97239438d44c98e7228fc26446b5999a09a40508d291a7e3554005863713c20b1c32288dd1c1e38942f28cdf04b614242b286010c0a37dc705889514a2398432a868312be25ac333894b1de23c0c28583eb05460b2454e85051dfe3bb476b83c7036e182c3048a131ab9025604a84851589050e43887cf0286212a332c2df126d14d6350873b00bd025604a8b3f1589125e2ce85de8447293453742018f42197438b8983132d045648e855f022a0b145938334822b1e8448e855f03f9025604a8ac481b31c4c22d409595722aec55f82df012a1e8457e4095822a025455d8abf0f36120c16f8719090e2d3c22a844b15fa0ae415d855f05be1b2c55f8b490e32080416f86cb1692139c38c89210f361f8448e8aeb0a6a1c5c25e869f10f2260c06c828b166200d402e86b484032594431865f05fa21bc43686c70cc620ec2c587870f021d44347836f1265045604a8abf0906120423d82df0e321f8424382010abe0b7c15c82bb0d96115455f873d09061c6424381151242247448f891905be1cd415c82bb0d9611544108abf0e7a120c27387190fc2121c29a84970f421f84056873b11c624942c5871710f20d0c1458a1d0445125e3d088210906121c1b289ff122222f42c5805f0e2e1a844d1831310f208ec5388282822b208443182fd0c360cd4145873505760ae416f84e70fc21e844d181d70cbe19744b8849706ae0d6c57d80d300be174c35088e3022a1e84431886d142a24ec34780090b16249224bc7e10cca14d44c1420192b21484490855f066a274c40e8201103a1e842af87e102c202a422d8351107211bc2a8858b114e1c5c30a8b130625080610081590e7608b41a881dd16be017a100c45b08de11cc41c82df0d960a2c55f85210f42157c490873d04021e84273865d0e2e260c11c858b0d4e1c3411685930dd6076c0978b59092d08064d1869f16ba1cec56b81db11c628741004b5d86a224445388b5d0789274e3d0855f12421edc0fe82fd0e2a186c41c846f13a52d9632c8b638e2e21e25b0c28b11960cba49bc389126d2d7e45e855096bb052c11a4b59933e2ce605581f4962706a423549d38ae607644e94afb917a13a24b8c68d058a1c5a492c11904761e843ac859309d2249448781d7043a1e0417f8afb15a6219438b8533040e0a0a35ac441031d14d632c81ed051627c4111c05d022902565628ab915762af4526848709062afc5a78f0b055237bc225845505be2d24363879b1a62333413480a10016150c31c85291c06120423d8cdf19ce39fc71f8c4b1a360a6c69485091a7e20346aa8d250c7e1b9c32289e111ba2bf45ac8e55167224842af80950f96189437d875d10761f7c0d7843d0d3a162c11187870f02020c38b86010d6a149c39786590c0a2c4a04ac9211c7e14a47018def1a62333413480a11a5234fc6aa89e111ba383c7128a4f001618e431f8645079239547308655157a1e6c16f84e31cfe1f8417e886505160cbc192805d010625c43f0891106ee152429a8a71133e0d1411a8225000602524b8cb0706ca316c0568565123e17a46ae8601151a284c6fb85db0c121a0c305896b036e186428083c7059a25c44878b5f1cd6188c76c8ef30cea2d8259cc48305be121c55e8abf0f362bf45268b4f089611545a486c709c6157c431871b12ca21b4437886b0cc60bf432f865d0b1618943ae883b045e1a7411487870f0207b435b836f16722d740c94b619dca2c3a5afc207121208d4132814913961dba4b8c84b14e225c25aec3ed096d2d663928b5895fb29342c7874515fa164c0cb81a10abe17a42f080ad07d12d3e243848305be2d243cd852112420e24575855f0e362d5c5a7896503da1c5a537c58f14dd2d6648e8b4296af132c0cc859296931e6c410852112420e242af8b490b3a17042ef4b498abe20745a44799833a1e642054b5383ae17125a0c2fd16812d4615c89530d410d061a28340969f1e6c431896505fa1c542378b389693229c38b84bc8ddf0aa4377494f8f42253a5a3c9171c1d23a611488e8968b155c4324b278fe21c5a392cabd0c4a1c94593476b91e61daa5a1c2fd0f4a2d062ab87ce8f631c5c3d84b3d96a60eaa0eac83908ea11bc2c1846b03aa1e6259dc00715a52ce6312849f0d3a07642c2493789ce24da59bc6c70eea1722599c52f14d104560ed88e3077222bc08a4b31845220d2597c1db05ed2cb60ee82f6812b02541184b2b8d8e1dd43804b2985460b2241acabf0d8e1e6c219452d8a5a20d20a2c14504692c9e1d58b530eb92c960ec857296471b9c54645ef98e217bc6374b218d661ad45694b139e722c4a58fc58f101e16ea58ec25b0a112c6e7078b199c4a293a578c2df15e12c5e1788270962b01ec2c84b0f9db23bb4782850b07d60a8c58782c8962737dc566ce0f1c4a17943258acc81f331c407c8c6e95e3138c2574acd9c16293c44a8e6115990d061a5834115e12c3e54e85051dfe3c041c98ecd0c4d2c3630f89789613089404a8aa9031d035606a80cf117a1d12580c2250e391f263e48ac295df398c73b4ae185161122556c7d50815268667981c519e9176e2878529112914b66998abd0a5a176c4d049df955a33ca303c6070c11265677c88af1df522de67986b719e922ae16688b71de20e4c7818675115518f608d86e513290b1e31e82c68c93)))) (q (q (ReplayFast.packedGroup 6 0x2a325c6c785125d2e2e33382d096372b14118849516352e2673a83c692571b54495492f925e2aea5c2c61d0df90d061a48340946728f43478a3296ff1b54117868f0c2a1ec24cecabf0f021e442d645b7957a1e742db421b88fa102c378899d043616c25bec25302661ec236ecabb149a1b743474b7b80d2015c195406d80da016419546c98d92291a3f9cd2511ae35043f94b7989de0cc2534c26d122519ce08c8229006a19cc0c64447853618c46738ab31a4e111c5348aba96ef0ed41d9873a96eb2b1414383b30ef12d0641c833292870b8c04f83751681142e28589428e0b22f42c944ad85e212b438247958f2a0dc25b8c173032e164a5b6c9110f312cee24283b108c1267e480899f12122cea3e4c7c91cd12da613685208d0f229c3434b5f880e2b123bfce03122e1dfa5aecd3307592d661ce848508c12d3e6f787fe928718bc3168b2886f30de455c40a78762250a049c0a7012607ca5a4c6d5157d2d1643789e310c92bf62488afc96830e241b248ab9dca22ac5624b39815a0dc2595c13305161052549c657152522fe5638a3b0d1e158a0f8c07d03e1206e1e4864a848f091c14f478b82aa1b7e0d981b083bf077c59e875a886f1e2c21b45fd8e760d8224ec58f165505963d785c480532ae424e816501720acc562839d076a2b0c3f0802882cb1274159848d117e11640b2826c8bef31c42fb8c6e893b2ae4159881a86fb28fc177431d957a1b7c24e42a18c2e2cda01fcac313a218741994029891a1cec40d82a106a20b84136837902d600fc014831d0bfa0df22f3c5e716aa1782309cac313a2184c49e833296672b1451bc13112810b9612082e4886f243c51b4431886e10c45684977958e1b544bb4a3794fe28dc2c04afd8b5e2b4a2cfc2d70b3d05ae0b58afc96272af41208b12964f1e442bc4b1f9e16142a58dc1271281202e4058ef887170acc1c54433845210ca4f5c15513d52c4e55e84e5026207c22d0cd250733168454642578f3a095a168ce55036e1a0c1e382d107312bf60b2822c95271b543c285aa951f0b8c40d4a419a3634945998aba8b5716ac5aa857893ff35444f0446b834a11aa4e9c8dd16351dfe7078e550efd265e1b6838106c925c669288f892cb38942f249379426150c55d46039576180c2a18a12924b163c2dd477f9bde14a46fb8e250bca1dfa47cce031a622af46f78a928fff380c2948a7287070db41c183648fef163c26347c99cd60d2452047bf8abe12f431d474b86da1dda303c6071ce604ec09087ea8e4b1fac73947199a4a1b9a365c513052d1ad656386cd0c8d110e22182308c170e2404f8364874f0ae41d3845a8c0f39cc3a58a2b0c0e182a295c031031513de154893489b329fc3c385788757165c1d542b198b6159214cc2b1053103160628485158913263338e4911f2398c4a844c58dae1b5425743eb8d7e1a72189c2fd16890aae0ed82aa859322f406940c5818a2b12151c739147e12c20d1cabd0f361b1c392418f9042116a08ac55f123a08043b184bd1305031655c8f0b012a2b0c23b82df09c6120423d846f074a121c1518abf022a027c58382ad12220db422a87350f9212e41558b51044a1a8445e80c504722bb40c7855f0f421f540e287170d3d045616f809515860e942378abb157e1cf42648483090e157c3d08115058a247419a87e90fe2239c38b85df0bc2268c189869f1306055c0d28b1f0469045608a82a3157e1e842af8095158611dc1d2846f05be138c240847b0592395408a8cdf199a316c12d850904d2339c406809515860e942378abb1a3634946998d3b0a5a0a8c16f84c909c6120c2948e03072639fc2438ecf10420aa422a82b90e6a37bc155873b0d4201fc02f88bd0b260fac6a487bf034613da1f5cee518961ad2164c9590a421c541c083130f9204cc22d816102b208b40ee807f16720b6a08acabf012a2b0c1d2846f15760b7c2648483090e2d241648a6f02290b2604a848715860e942378abb09060a8c55f82df09922d3c15c873508aa0aac39d86a100be22f47728457090211dc2af87a105922aec4988a5d155224fc26242c99c7e14a47018ccd04d2028468d8d2919be339c62d825b0a1220346928d410a56002c31b82a91bde18fc32283c908f6136407c8543072639fc7678e550c9609e41648abb0a86346c666826919be339c62d825b0a12203469282790a5e35445468d5c8593257c2978df70cce354470589e1112a237472484ff1cba293c7398e61078e39dc3fb42a3812a2b0c1d2846f15760b7c2648483090e2af4365809f160e0ab44888821157e1cf43cd82a30e4a29bc5a082ee854702547678e7f0d9638fc24185291c06027c4508def15860e942378abb157a150c66682690142346c6948d311a7e355466f8ce7090211dc23d8b0706da1f244d08ab31a4a1b9c4f088dd1c1e3894527800b0c6e18fc32283c91caa398432a895f0726115c1568455044a1c6473b896b129619a47728ef105363c0c284850b087a0fac30082a30c0a0b246fb8a9d1c16141444a8a8f1dfd1c6652e8aa90ffd1b2e55f8abd0f52120c2af82df012a2b0c1d28abb090e2d2439e87190f9e1c9448e86cb07c11c6604a8ac3074a11bc55d848305be2af477284c9169e0aa46f78d1b199a09a466f8ce718b6096c284880d1a4a1b9c2a18d310a52380c1c98e7f1d9e) (q (ReplayFast.packedGroup 6 0x25c56040bf8abe2afc3d0853b08b6268c410835d06b60bf443c87cf1511012604f8c5b04b618c4050800b15b6337c6738b951a5618dc68d87f31aba2b24163803314da00844008abf015a1e8405481cd0daa1d04666850908de029457a8ac509de0e741c98ee50d4209b41168ac107420a1c4ac8def1c7e237438a8b3d1e16118c22d851d189609e473f8521104629044908e03151a157c29489691c1e37dc16085e30bbe19140998e251c1603bc38788e70792094c52788951a6639542ea83df0c9a398472480cb1d9e257c73b8e5d02ea199c4b5860719e6252c1e385030091025e48e83370b3d01267788b0e80672afc56d80a9039a027c62d825b0c6202840058adb19be339c5ca8d2b0c6e346c3f98d5d15920b1c55f87a1015a2b14277839d0daa1d04666850907c608a4625856514822a3448b81c302b204bc01981711bde380c6fb852909fe19142f2822908de33343d08cdf158a13bc1ce8159025e0aac089818d02e23cdc47080bf1c0612540398c6f0abe14a47058253090e2254145828114a20cd40e08231123a126c5008097029a395473f8a130d3e39843ff87511e161954341804887c72b6c66f809f18b6096c55f80ad0f421b543a08ccd0a1211bc31880a10016339c5ca8d2b0c6e346c3f98d5d15920b1c0528af5158a13bc1ce83711e161974330865f0e2a13dc29d8e7f1776118441086a106b637bc701847b090204bc15581130a5223742af8f370c8a383c6258e250aca17945208a8d1bee382c44a8a51008a094c145828110d21c6c0e0887110d624741fc89571caa126c5098e610ffe195434181b715e507363d08ac509de0e7456382d905be0ae4143895909620f8c1eb87150836094c243813312d1070e55f80ad013e1e8436a874108de02940548ac5073a1a84136822d050e256438a852112422b142af889312d21a7c099825308fe12541ee84410a5501260db81cc808b06442948e03158a10ac2138495008a000c47080490392070c113869d15aa1ddc1cd8ac11c7e28fc4608769159a2a145438e5495b702945ba8ac5073a12140b5846f08c1104655f87a108210b6656386c505b1270e69f8d54937b26f44e18ad2810b380c2948ada80b7016c042832a8d7733cc67a86bb0d822b4a2c4c58915852ef61ae835b06490f061e08ac68b1304642ff8b870b111ac679b8acc83270464358409d8f022b4a04bc097013a064a5ddc48317751036159840c97770acc22c4b5b95761b5427a4b17962e2b1a455c58316b6162233dc61d0cf51c265008938885f27442b941cd92d60f1c28088aa81cf039c21784350e1105164d18144835b06b40e64bb999ea33cc6a38d4914da1d1c22041cd839a13d2570c86715c12ede23f85e302b608d25dac12908392ece5d68a1297632a346a88bad94da2eb2549ca93157d086642f821910cd108e562847b0846106a5d7c82106a1279e49083649383132c0cc84c684af247412b474d93ce213441c86b08d570674205890304690be627182f88783138c1e041858b8a061429146578abe132a0e7cabf111e223432b87850daa0fa453f8a8105c62ae44118baf158a187451e874d13a21f84260833312ce26241ce842b0266073c1918537090e1e842af86af13361aac11a89c104122b4c48c8334975f223c260868e8e9b18743c28a3d0daa1d325d6c54312ae2af40018a010461011605180448e332aec68d8718975720e42438460945b1a3c5164ba985fa0dfa5d3c2a50b8900ee15d803a88d706a42354ba59042102259dc8391675049e0938536974727445c24ba188de2d625cfc22d075216522aac8710aa9277614589dc80e72b141ce80728f570acc3d540cd8b4e22f406644db914e136a5c2cb8515852e763cd8410970712141d8846096db13bc4f84b41876a11624f4c9e908112cf61148370966f265c55c429f870e0a7a4b9cac7118225ca588cac5051219fa4ecc137024a17ba44bc3b115891cde0d081970bcd156611785590e6d0b0649082c106690a3e1478cf3014209a46668b1119e91a66171889688e32b0c23889d884ab1a6412a48ed86ea2db210dc21b1581111e47684468627047c1894b2f966e2aea4dbc9b715852cb6410835e95e311bc5a040a7814e2b120efc1cf03bd29be5968ac693ab2cbc56348e394de2b0226ccaf1158d0eee26c8abe8447088c56041db8776076c47146db958e15f45c185628b7f16fc55e442d885a2afa1e5c3cb158d16ae55e8b3d0b8910de4ea8436856b0ad436d43e98b562afa01ec2b700790b1644482c482fb0de41f4402382fa39a200ec01d0032070200fc023003e07025c6c4ef064d2c1656283b1099d1d9623f880f0eaa1d942de4ae785161fc44898ac48c2318445c64acf95862aae29d8ac4932304a455547b193222afa3c5c4591616118a34bc16b08111886370827c8c1f188430787b088372b1420f8b05083512a601c878a84ab1e4c34b8ae682fb39ac12a40ed8ab2170c25440eb81da2b3c075849482f705f40bd80cc96d707b4434442d885a2dac1a14b9b8e262e5a5ccc68f158d218651e857e84bf097c116420d840e083443048fb930623ea5cbc83908b52e56559856b12f92e4e3308abe9333266420a4b91861e39a20b7cac5051205ba5c7cabf0daa19e2168ce550d0625ac7728ac51d9e252c7788ac30cea0e4c1684447888e) (ReplayFast.packedGroup 6 0x11ec2408ad0863f2b0c1ce84568637289c3004317876e13c425283ca862304cc253869a861f28c456141c395761b4c3ab41b98c82190c4ad8e0e8193032462d825b12fa06e466681c302aa032462d825b12fa09442048ac48387337c2848c4b0561032614d897d01922ae455d8d1b1a4a070c04f86a105590bae49082df03c90b2614d850884f3197425e40c9801e005c064425185720aec064424f85be263a102c29b12f907de46e86451c1e0f2454841e99a66346c6ae85a083cf14b454641e58d421482064c1e505d502ee05d80c9065d0796362871883b3339c55941cd9306125c11741c791562b0a0e1c1dd0dce0baa0dcca41151a35720c6c1070216046c374860e819b2b042058911019905d60fb8478829b121c24286530d3d02fe1bb874a816f2ccc20d825302660122059c55f123e27b419a40af88de072429540458e262aaa017c033158a13bc1ce802f0de60d941c38777008a28dc159855f12420aec15c80b7104200640198ac5073a2afc3d080af158a13bc1ce8abb098a1e84127855f1242121c4f68aab083a106c38983bb02660c3c18d89dd05fe0cec45c86b30f621e0417e8317033207943b28739063d02be42f87ed12d1011656283870eee157c4908821003213bc1ce8ad1084611ec4ee841d10e604cc0988391039622e455f402f80660d4200ccabf158a0e742378019025e00bc17086a10e2900be0228ac5073a19842378461090624742af8487005e0ce41004045808a2b141ce86610ca611bc230848716ce121400c81330906157c34e840f025204bc7018cdf199a09a4050800b090211ec785803309de0e4c7728e55131e316c12d897d0a1234ac31b80af10420aa415c82bb016e1a846f78e7f16da2aec68d82390a52248416087b70daa1fcc38b85550c7e07b40f581e90c8a02cc00e8031039210f438e8d5d1246246c5208225044e2b241888a8d15aa237402f8df71c7e1cd435840b39cfe0aa46f78ccd04d2028462d825b12fa34ac66f850902661a7452e8ac11c7e28fc3e28c4b16ae1c1420582b105fa017c1b9849f03b2357439a81e712ce3cdc7678204815f2b141ce846f0e2901165608ac5073a198423784610906157c243865f0cba011438a8821012e2aea022c045158a0e74330846f08c20064207812f09de0ca403f86a10e290116562839d08de006409782e10d421c52017c08107122b141ce866108de118400c840f025e197c32e803309de1c541d382bb016e1a845b6826d157608e41a68ac106620d9438b8a3f11ea0de45564019958a0e742378715158a0064143828105160e74330865308de1184241855f199a09a42428cdf19ce380c050800b090211ec2438f0b0cbe2d9c32e803309de0e4c772882105520aec05b886910be37bc73f8abb1a361b54438886b123a14a469483f912ae2a5472a863715662b0471f87f31a4a28fc460863f0c8a00bc32f865d0066248456088c1158a2aec51f839d0cc211bc230891d10e21b5415d855f090212142438b6709de046408b81130d4209b411c807f02fa279c19587170ff20ddc3ea82fd0816075c3e28341127e1722017c02f05be0c2479b8e691aba2b2413188dd1d9e2b3432c8df71896260c1178447008a1442017c191123e2aec2af899702fa279c1bb802f158223840e482290d3a1bdc3b482fc805f00bc3c087870676093c56881b9037a02cc0578231047a01e417e862503e501a61b2838314e901162ee8c5a805f2b0443586f705fa1adc3b4869c80332b141ce84ef04a61094330865308de11842418481090a121c32f8b670cba00cc00c8c5b071202040228429084e03841ce86610ca611bc23084830abe121c32f865d044e0ddc1288abb0e2a2b041eb83d907b6208404b802f171a01a406940458e2a2b14214842701c202041c4855f08de00cc277882105720aec05b8ac1157628fc460809714d205345c6811306b206441a0817480333574562839d09de094c330865308de1184241855f1c06121466f8ccd04d2028400584871e16197c32e83931dca096c4be85091a56063441082a91bde39fc55d8d1b0a52349400c822708ee0ddc1288ac11c7e3cdc1eb83d907b6025c0178ecf1caa200453682628033194c562839d05760ae416c80330cc22aec5a482a91bde208421284ef04a611bc23084830abe120423d8485090e3c2c32f8b670cba2b0451f88c1012e053416f801900f208f407588210abe194c3308b6709de2cd41368359022606440228079067e0e6c5c688730f9d01163bb81b9016602bc0f9871115d618942bf871705fa2daa00ccf37092a2b140758ccd04d202846958d1b0fe62b2446e800b0c6e0dec70185290c8a2aec5a48e7f08de006400e843d14822a346fb80bf0702265c136811306da1e24022418d958a0e74237871482eb0b242c9414d958203ac55d8b49104210a44cb80bf092a03ec11e835706ca1edc17e849f03ae2bdc27440bf8eee071c0188b00806700cc55d4049890e25a2019c09f157e2b6c62d825b0c6202840058cdf19ce2e5469586371aba2b14277839d08de00cc11e8801004201e468d87f315920b1c024823b02b204bc15581711e6e09e47018a410abe2a3448b8e0f0c8202fc32f8f0b08c2121c0a6828b09ee37bc29483351bee39fc48e8e55159a38fa0a6c39d08c2121c2af807909de116c55f8821177a))) (q (q (ReplayFast.packedGroup 6 0x13e16f804f0712148455c404f958a0be4027808f08de22ca027cabb158a0be400089e1009e25f411649e18abe26d455e8abf0f362b1417c86d7132220741d885f108de1e2c38a88930e3620544d181fd03d60f845028b5692fb11bc4be49b5958a0be416f83b10dce07744d2cac500021c4c23788b293232b141d884850a05263e3f38234931b112c20f46978d421a5a4bec16111651aa632986a88f8f22f43e3497785522b141d880011572228405280d892e30de41b14967801e1b14087450f9bf2143a1f4ca1114320fa24adc2a906ea17f24acc0ab1581254e55f86d50e81253e3008aa10042277a346c7d70d19251639d88a0866f157c19b8874927f3be44e28efa884b11d421244a18942148219cc29b067233323a6ccdf0e991d2658c8749126f256c705492794ee2012491c4e705be0caa48dcac913e9245e562839d09060acc3c548f5954a21fc28a48e18cba26d2406c6a108110a6e14d8ab3101a263416446ab9a362aec4bf86ab0a8634cc55048dd917a017a0c9c229032522ae363892680470f1c0118e7290bf06ec559483183762a823ffcabd1576346c2a189708f8327443e047f9958229342d347ed957a1b1458947dd8cbe253a143c28705b11dde32888d68ed3157c16047659a622a82291cabd0f36148a06cc47501b11d5e45386f88d0f1a1c117425b84b62acc406898d16391d360d78ce7101a0ce46668b1c8c6b1454552856b199906fe31a81be83ff14bc3288637034e07fa3a5c52f0ca218dc46b81fe82c706bc0b147499c4e293a38ece2714a1179671385e48e33389452841b9922e06e237bc9171c211ba646e81b88da7237470846cf9aa62782355cd5315190a3e1478d288cf70a3c695400b851e002a050c0a11a5119460508d2a8a5f028400545078a0e14ba300c5070c0114562838d2685370a6c28a4631853618c212dc25b0a2909563d182548baf175c2af85d903f919060cc876484e309c45634093957a2b140498bb48c1f1aac56044db8236136a302ca43157d15664c185588bb71c7455f45d58dd217522d0c5a115810c1e3288306862304b41884049890a0122296ca49128914265d18ac286270474189442385c2108a0c6c93d031912e60568b3c8583121c16041df83be2af21d3c11f074d0cde23f814485b7194c370867a85632afc15886530f0a1e8459c88a08563357466682690142002c68d8d290c6e192456487f312fa096c62d809f07121b4a0dfc637037d07fe5648648837f0cdc32441af84b618c20d3cabd1a62150c4e14175955206f40df8ad4815f08a41f440ab910e2b1455f86f7199a285c5108a25143e2e04171874b0e3a02b459b8b551572312c14d81a719be19742af85c70e9a1424057848700921a7c0d784bd0266069411d8e3f158a1eac70188a10a5237bc66682690142002c14d897d1a5618dc46b863f0c8a0f245788d3308f61204243855f0cba0ec478584e31dca39fc72a8abb1a36349469d852d13c223747078e25149e398432a80ab0192077439a8df71aba0eec0f282ad06a2116c70586bd05820ac41bb8713112a39dc145860103fe1b3c4b580b7142614045a782d107be3b3438c40ab9c7e22842948ac50f56380c6f7829b12fa333413480a11a56235c55d8d331a36349469d852d13c223747078e25149e002c31b863f0c8a0f2472a8e610caa11ec24084870abe0ec478584e31dca39fc25c85db09c60ec425c848700fe0b6c02f8175117a03fc055847906620ddc1b0836510421eda2edc6a103ca0ab41a8845b05820ac41bb8713051618040ff8d5d07761b3c05b860514261af41eb8df70bb62d3c73b8ac31d9a0afc38c40af958a171c2af823b0f560ec4271878b10421a8439a807f00c2164455d88bd015e04cc0d2862b082a07d42ba8afb08f20a2c39f87490f0e27745a28830815f2b141d88abb034e157c32e84e30c8222e4561860f0eae16f42748421045204640574757892a01cc4c880b68e9b2d5455e862b0b8a2aec307474b944a287c46083f0834f0ec424284530a062bc456181a5034e19023a1c00709f11c7632e851e8e333954341896b12963bc433a81b7171618641e38ef91df6200c58788a315611bde50f888f111a2a4c55d46b389361aca2fccc710bf231ba19fc475067d1b9e39a88128da70dd415483628d7f05644bd81e48d6724dc5ae46b185520bca321c2df104519062768aba8b730de41b2419b82e6066c2dc46118f721d32307c65d0b1a1bb42bc460992222c1c55c46078e262e7a2eac611157516865268a648acb12144f5452b958e221c53383ca85f30b7c17c450388de055423044ff957a0dfc3cd8ba6875b22f44eb8aba83df284c1d689a50e1105a60b481ee898b33cc67a801d0d7e2a0a253c7610f31129627884e30afd125e330846088f32aec2dd85750f0e0bfa00bc017001e004c563848f05b1119644a8a5312b61822130cabd0f5218ac130445d86f222a455c44578fba14344828ac088a705545c1443d9d9a3b5c52c442585521192211c0150026254a1d4c3a908a50f8e56281290852094a1eccac30c2a1c0a183c62b060d0e9e09d8742873739a44808e6a868f2b1c44389768397072c1a3439195820314275847c86db0edc5af41f189e2299c0f8434d87120b741af433f8e26117219cccdf0ad6076219bc7f3159109c636282708663) (ReplayFast.packedGroup 6 0x37dc3694019885e2b0a004c04d0abe25dc0048ac10faa02ac55c8abb097e12ec251873913222b1427182df103a0ec42378045002602940308abf0daa1e844cb804f004e01dc1bc8365070e00640418591117a1c14468802f05161f9c194808d068a08fc0e9823106821e2402380f1072d00be3b48867092e21ac17e815d09ba09f200cc97700122ae402280a5158201342518abf05be2b1455d80ab0faa1e8439c855f0026013c013807706f20d9436a806108de12fc40e83b10bce027405282df132e1e8455d86d500c2157c56284e3103a0ec414587e7011a09ac00c88dd005e02dc0e980f70f12125204ec7690b66219c24b8a15143a0bf43ae80af047e1cb424a82310502106a046cac505fa08d440a80030fdd01de052881d075a017c2c8808304d60bf4425837f0f4e263a013c97705be002439c8ac101561f54026855f008a004c55c84a3014a2afc3d0804f1cfe018471f85291c06264466f800b1a360a3c31b8def18b61d343f9863f0c8a0f246928c4b15762b14271881d07260ec4772891d08ba39541d6805f0b222af469880830a8634ec13589ff05fa27d43dc884b1632333473082c9129e195453b8df71c162254341896b0a02009c42d8d5d0cb216cc7858a131d9e287403b402790ca0a2c3f382350006009a03bcb4f1715013e5ab845d03390116026855f00122b043ea80ab15761ce416f8abf0f4201145ab8b710b1e06742d3817d034202b42f4404580122b042518ab900021c4c55f87a10abe042455d881d0236011404b846f13222b1427182df0762013c15d86a10c0e044c0998311067a1a7424b819108821adc20787e70ed20172027c4a10e2a24840fe404d92ee002456087d50156128c39c8991103a2b14000860915da067420588bd0846013430483890faa02ac55d84e305be20741d88001021a285446784db00ee0a2c3f38ae70e5e020c55e8abf008a1e6c13582fd046a212c0018557004d0136389804d05561a844d2404d95762ae4251873915821824055819d15da22f42118abf0daa0114205838909c60b7c55e879b0eba0bf425082bb0c0e04cc291808311a20c942af89e4804f052c24a88910d39002656284e305be0be44da8abd009e2aec01383890012285c50a8a0514ce01342378ac5076210a41fd85fb05160b9c40c8252809b013404685d11509023608684db1581013655e8a15142e2afc3cd810d009a2af4533838915762b1427182df07620a2c3f3872f05ce020c350826b011a08d407d8252809b136c5604009804e0e244da8abd05be2b14271804f157e1e6c17c8abb021a01340048b8f143a287c26d8ac08013000440e89b5009e009c16f8ac509c60be41c4804d00122af41d88abf0f362aec36b8109021a046c237809d084e10a40b9823d0e4e066c2cd82310b7e020c1928403092e0cac35080b1009605f41f48a0711b505ce013817f02e6027c55c417385be000440e89b5009e009c56284e305f20e24026800902fa027455d8173000612544ac8ac1147e102c463807682e725dc56282f90dae013c55d89b5157a0b7c2718001157e1e6c3ae82fd103a009c1c4804d001202740b98ecf085614a47018def1aba34c44c88cdf1a360a3c2a189c3159227d40648df71c16225438c8ccd001618e41bd864512ca08d428688c71caa01dc73089df0caa1a0c15f8959059216cc5508a1d14263c2c5a78e7f05a103ee00180fa82ff1f545604173903a19644ac409d800220744da804f004e0b7c56284e305f20e2402680090dae0ec455f809d090e0c8c09985dd0a45027656282f90dae013c55d89b5157a0b7c27183b1157e1e6c3ae881d004e0e24026846f02e6027417e881d10d105ce5048a0b147a17ec1f9409d83362aec55e87270b7604641fb89590cb1002656282f90dae2aec55e82df09c60ec455f879b0eba0e241bf84ff10de21b415282fd026616fc0cb81730b36020c0bf832508de002436b846f0b7e065c11e8abd157e1e6c55d83b10856100c24a849707760cac35080b100960fa45038a8110f616bc04e40098646121c38d80090d161a141dd830115fa12442dd811912aa0fda1f4c8e90af10cae237808f08c1013655d8abd0dae2b141d8828b0fe21f9c17383250d42020c04685bf082a094c3ba80030801009e4da8abd05be2b1427183b1157e1e6c17c8abb0dae20742af80270656009c56282f9009e2aec5608a3f0156157c4da8abd05be138c1d88abf0f361b5c4c8881d021a285453384db05161f9c55583e912421cbc1978083009a2a143ef86a1046a023400184150802094a1f4cabb158228fc2af879b16ae1d4c2aa89e105fa127c597432b8eda1d7417e832b07d22474490828b0fce0c9402e82350106000c2a585b687d32aac3a9432b95562192013cac505f2013c55d8ac101562ae44da8abd05be138c00083b1157e1e6c36b8991103a04345c98455089e023c1dd86a10e760134025832b142a136c145872f083e26644908357084e009a195cac1147e1f5455e879b103a2b143b6875d05fa1ae4490891d08ba0304195832508162414145834b046a196400183e88d732af43cd875d0eda2b043ea855f103a2b140fe89dd06fe278c4f684150fe21f9c0998329046a22e42e2845f0d721ca427c840a87d311441184027957e138c53383e9045227844ee802693c31e1c4bec7810799)) (q (ReplayFast.packedGroup 6 0x18e46f7837b1d9a3c2c73f8ee500760e244ba826d00fa0ff477c829b0ca21ffa115cc5b04b619440d38ac913ea2c64730864f12be0f54625822a84bb0ad413688228343014479b8d5d157a150c6988ccd04d214bc31c8ab9158a083c6f7837b02aa2e847668ac31e1639fc7728e55005e380c29486450342316c12d8651034e2b244fa8965189638fc58c8e610c9e257c1ea822b8a2a2c8c47c8df71df23bec4018085114614c4724893112d62b2a0d0cd5d157a150c6988ccd04d214bc31c8ab9158a00640d0820f1bde0dec01785291c06191420382bb1042055424284611072014479b8ba11d9a2b0c7858e7f14fe2a0477286d51caa0e2404f8e3f07920a6c32881a7159227d458c8e610c9e257c014837904ba09b40968323024e1ffc77d822b0872228c3e34127806200d405888710edd01465628155003206845d08ac31572083c3f08abd0f3a28f46ae85431a623334134852f0c7237bc1bd8ecd1e1639fc77286d51caa28741d88b3b1422158420485830ec21db47018821091219140288c4b18b60a6c32881a7159227d44b282bf0a2a2c8c6fb851b010a257c298896b12963bc433a8e3f1c9239741cb8801024e24c21cbce73078e2c3c3118619169e284c68d8600857f008449c8127915e049a115c90d101624fc3d784f90f0202f20d0cac515720684107c155085d06865608abd02aa2b1400c8ba1158606840dbc4a10daa0fc4470868f12e50686562815517422b0c55e855f003212843ce87e1147e1b5455c80ab112e1eac22982df167610242398821057201440d08997036e0b7c27180ab15861f8450a8a5714c2129c2c1876106f205f41b28b57070e0bf44318ae1042e1d0c21841b792561db4519893b127a18ec0a0876f05fa186c3ad857283432b1427180191572225c0558abd09421e7456187e1147e121436a80ad15b21cec21f823b025a029c191828b0e62196411781410ede27841f0405181562b0c3f08a3f0c121d6425387990816285430d875b115900a656187e107ce21344398050803300645638ac505be27545378b750d2d006600c8ac503422b1a00ccac705be2b0455e8ac7158a138c1d8819b0e721b1c0db878500520a842a78019084a2b1200ccac30c3a1f842af84f50f1a0064394820f1042101a107c7e113a20bf44d482fb046a21f410789bb15c208ac27c41b7958e2b1424283a9158e2b140aa81b705be005c537880c836f2b042d58ecd1cfe37bc5638ac5076213640648df70b2202147018d5d199a09a468d80a1034e2b244fa853112d6252c72a85051cc214a42978d31157a150c31c837b0c8a259428d82bf02aa0fcc5d28f3915723c2c21e83c7036e2d3c509850b1cfe3b345618f39158e395430483e71c7e0e5a285cc5b1caa02142828e611a3634c479c8ee507aa312c285405180a202c22d5cac502aa2e822cdca2b0f6516465638561157115c6439887100a229120e5c86b0fce2192088c1cb169d043e116848f0222043a298ce550a61152e1c282b513e114c634185051cc1146e72a864f1cc238fc168450b854e20c2282c719126e1c7225dc4b3073612ea27fc80b127e2b4a0fbcd331c0614a46f7852f014218dc1bd86451caa1fcc69281f7159234ec7348e6b0efe24145d844df9cba25ac21d8aaf05791356153838e81633b340588ac287ab3b346388c6f004203d41ea40b1950602c2264cbb3169d12fe48283f90d6512ee59086bc85431e1408f813b05410f562fa8ab701632a7c05843cf9c062d1c1ea42d3879e0b4a25bc79d0399100669d851508022a92251c2df05c615c2250c88f15d512466fc8e0b12291236294888a88f31e0459343a79a920e9c6a34465823a047c244444f93a2113c56243af95820bb41d7444f8f820ccc215839d16650f562948b18872b28f436a8aeb0fc21a3c28484a5073a2d641ea8537089204cc145839509b608ba17ac2f516ee2282220c68f0a5510be23a82a911422ddc42244278d2615745bf4425890a0e742814423949a200c45a82ed0fed108677c8efb101622d44e285ec88370f24168864d12be1322207c58b08f10e5e7728e49136639741cb44038d86032a1d5c727075506ce03881b28803007c49c41b1890a05540d843fb890a0ea61d883a887ef1e043c887230b690fce41c8b8287d304cc19143af8b1622242c943a982aa10921cbc96b12960af43bd83c710061c920fcc1f90dbd06860aa81a0871f2c0c355437d88ca39221a0cce710bd0cf63d785aa86571b5456340af9a6602ba0fbc7770e962b240fb41cb8396284a17cc2f90a8627fa17ccaa505f10c4656383b1162d00be159802e8603225438e40619582221c03042f99a6634ec0e586ce848f137c1c7824685a337dc16842e78ab6167a057caa5015d0b965528b0285a31bdc3a4426b9542249a058c6670161072e68d8aa083430ec428d419d874a20920cdcac709c60ec425b4197953a3c2c28241938f0e0eba0bfcabb149a02f421081930b7505ce40e868c82bb1e8443a41138daa346c69280fb8f4219e4666829a81ef337c3a688f711e903c63568530816f0f1c72a88068163254428540af9a761aaa04ec4df09aa2b42046c5391caa397203bc2e51579003e009800f02b20ea2030c37d1581013e5168ac6809b33cc67a89a103960702023c0f5157101160d38d1d0fe500be246878a804f) (ReplayFast.packedGroup 6 0x554206406d86da14aa014cac5157a1b1c00c802915820b1403687550b86157c0498375055200641628a4d015a170c1b080b5055227a205ac441158d024e049868f04c21a1a049cac5158e0ec40498821080d024e5638ac1149a2af4363801902aa2cec05a891d157a168c3ce8ac10bce01d45268641063101d60ad8074810b2af42d1891d0eda0f8418c80758f4e1dba036c0190abe095a014cac5090a2af4363801900ea00a45638a671582191c1db806d10421e2a036c55f076e00643f08a3d157a299c04f84850d8e0554212805b00da186c2b9879b0eb501b600c8887044624f449d87e114fe2a0451e8abd0d8e0bf43cc876f0f9e243401a806d157a006429f879b045e1a54186406d846a0bb43f4850d019a085c4a382290f5e1722014c07515821f845268ac508a611cc23484850762140c0aa8ba5167600ec123809f157a00642af8029150229fc50f8a1d0a121bf41118761038e129c3cd811905fa2434256876f0f9e24741c18035042e219c049806d0516027421889c8805301d42948e031bde2b141d88d5d157a150c69886310a5e18e41bd86451582114c24285031d9a3c2c0aa8ba5167639fc00c8f39010a05545d28b3b013e06240c387cd0f0a0a8401480f2810b333414d8651034e2b240428b231a363492042c5391c7e1f846f78ee51bee021420d860907ce108a05ac83b157902c609b849c80eb027c450406d957a1b1c19e4067957a0904272813102aa12143f686c500ea01ec0fc810f1259016e41c846080a30ae41a640398a7e2122014c5190f6900665608019147e00a40288ac509de00e41db839d15861874227403982aa00a400c8785158a121401c8425158900e6561861d08c22bc426086dc80532b0455c8051158a006402d80b502aa10bc2948e031bde109476684851e1639fc53f8a81199a09a42978ee50262357472a802907620ed479b80f918b6090401c8389007629a4033855f1c7e0a2c14083ff1042346c0a78ef9014201b431b8ac9058e2d14374816d0792398414d864f1a4a07dc4af8263016212cc29384bb04ca0fda07ccab900a22b1401483b11e6e0afc05a8155085e14a47018def084a3b347858e7f199a09a429781bb1dca357472a825b0ca218dc1bd86451a361fcc6928ac913ea259471f816d1cc2193c4af83d518960a9c1c78df70efe021477c8efb100614c472484de812706d41128a6280cf0e2401d8b6880532ae400c805b057e1f840288ac5016a055421785291c0637bc2128ecd090a13bc11e8f0b1cfe29fc5408a3d199a09a42978ee50daa357472a899308c21e2c145883908e611a44108d1b014218dc1bd864500ce316c1208039072a157c71f83c9168a1f24325895f00da2b240b68e6100523cdc50e8a1f0c12129a014c7a1013e049c058802910e20c4c1bc837f0d22033c2ec843280db333413480a105361fca033cab9158a014424284ef0032016c11e8b330262031c0aa846108e611a403382bf0fc2109451e88390e621e2c4108993051602d42178ecd1e1629fc54081bb199a35743d0855f168a1f240368f37143a287c16f86f915e20c3c25388ed13060464304833303b622a2036ce7f0a52380c6f782690a5e346c050863706f6191412d87f3159227d44b28e550c96257c6928e3f02da398473b896b057a0f1c7398e5d1c9202146fb838f18960a9a033c7b3086a03e202dcac115720afc3f080190daa312c0288ac5016a157c1f880fb1cfe28f40dd8ccd1dca3574785842500b60edc1d886f516ee15f44b98f37036e0b8c2ed830f0cba13b434a8e3f00da0dd4154882d107a019a036c09318b602041c485d900d9024e2948e0304d21d2c3228777159237bc4fa89651d9a3954115406d8e5e0cd2033c7b706cd016e56282bf1572014405a8019084a1214277823d0daa0fc40aa8b750262264c59980c708c20a2c23a883908e61e2c02d88210fc228f4398855f0f4213bc16f806d015619644768b0700ce08ec0ed822f0b12161c45740678e76279c5ab824280b73cdc0db811318b609040408039013e0e240738093117608c402d806706b2034a089cab900a22b1405a85291c06357466682690a5e006436a80fb0ca218dc242815508c211d46f7837b0c8a346c3f98ac913ea259408984251d9a3c2c6258e7f03763b9472a8e3f02da39843e1864f010a257c6fb83d509a9090e17e837e847b090c14f422b82da39843e1864f010a257c6fb83d5045501b611e82df147a1b543f080ab0e6223b417e88670ede24844f3803500da2dec0568402872b09140aa84851666118423980e68667124c4358837105e1cc45db40b596ea13bc14480b5076a152a15fcac3084a2b120d9c39d02aa04c436288130c0e06cc1e8414f848229b4254814e856b002c31b8d1b051d08ae15380ae841f1c5c28f40398102038c01c809f0712037a028c05115810686405893f04ca10820b6cdef1c0614a44e9405180322af42508051147e2b1436a84c1034218740e789d10d1e0e543e08333094a05b4215839d0a6e1124099828b09b626220d0cac5084a2b0a028cac11aba2af42a18d31199a09a4297863915722b141078def06f605545d08ecd15863c2c73f8ee51caa014479b81a1076a097470185290c8a38fc1e4822b15722b140d083b504ba014479b81551742083c6ae8abd0a8634c466682690a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7a1c7cf050a2d0e2e78180fa86db3c0c58f43679db23bb2087cf0b021d04ae785812a869b3c2c314415b92ca056a1a3c5e502b50cf61e4815a84b31794326405580aa28a2111caa51451077e12c8222807300e40ef412982522aea0d9c2df03650a7e14f8ac6818f046c06340b5816a2afa01cc0390c69064e1638192867706fc0c9433999e633d44d084c2854f2b1c366886081ef03dc47b82a6840734941018398807300e40fc43338c2e1eea18bc80111d50bde56382f70af50c363f88066860b120c17fc39d0f150bde5c3856e85e32b0451d854685cf0e144ae42db8a522c62169c0551a750b3605788048253186c0eb84f481d304a407442bf8f361d7215ec28b0cb105465dc8a12805f054401741df871e15ac5dc8ccd03bd0a9e69d81e6842f085c76641d183a22c92150c82106bd0a7e1d284b08043008403d426184c22af2148ce5d0a522a5a143c7a30f26149a130c6e504c1090e40082428127221404942638a4e12ec4f1869e8343068427f891902b9024e3f8809284bb1a84459425589223922123c801156d090e51581c08483277c550423d94c2171a115c48b06621182111ce03091908663368ee4842f0e4c562420f8aae0faa0fcc631067107de33d88d683e738fc0b64075923a01d20f8c7970b69077e03d897e838f099411a41bb80322afa0dbc1bb03b106d672e8465152d00e60dd803883670ae439a8534836324441b0417b9dae05ea00cc0191586109456241939c0614a432241898c4e3c020c3c2cd0cd105fe4a5866882f7252c77941639cc639e20adce610c9d05567308e78829f14bc31c400b801618e2098c52f0c6d04b6005863682573cdc33e41279e6e18ba089cf370c59043e79c867c81f73ce431740f99e7218b2079c37906c903a62788a3881cf1e1416d40b1823a02c206dc20f157d031e0868756817b0ec4373404b80962afa05ac6c708f1029e5ce8abe813b03ec55f4093821a136a042c8ab157d01ee02a850680db2e4c38f40558536145201dc8090f7500e60b18ab2805f1d8437f40298792193200cc029005e006456283b504b900be1ce8ac48033157c0148ac1005e00645638ac5090a221c1db891d058a293401d87e102aa01b44fd8761061e1a1c01c8222807700a4560802f00322b1c36a83b7149a1b6c53f864714be2954443803b10421f8403d8019058a262c38b86d5123a29343c0804b0b86260c0c68b7f0c2a1a5402a807480f70cec03d87cf1396085c2c1407b8fc2293414b84f9081501d62aa87a480971e043ca402f80520ec45624029805e2b142038ac1003201d401d8ac502aa121402d87e1005220844c5842500960b142ad807705cd012e025828b0ef1012e00c82c50fc20554562848500b6262c03d8131149a012c398853680f7170c4c180778d1e0c3a03acac5090a00a45638305080e0aec143404b923a012c43587a1176d019e48e833480ab163c2cc8701033e179a025c91d10cd00ee014801904822b04526815500761f840338ac70daa221c5628485026201b421280931582019c00c8ac70daa2b140368425005204c444387e100762934120882105661a3404e83b7076a25d437a8317089a191c295823900f601dc0f980550096021421380190d1a1c5c53f8a810daa1f8452680a71396006452a8029158a09140988485110e1f84526809f00ea221c526887105fe0cec41b87810ed62d6c30d831880eb219c3e7828b1192105c2a483650262090406980e901b6039c0d8822704aa1a240bd861109f21e0403a40a7861e1d8434380390b1e1d1c0bf80bd006a1d5429e409d8abe006448e809d05160acc560806700322b1c562882110ce21c4014848502aa016c2128131110e1f84526822306321cc429b409d80521de2049c36d080e2d044fd864712ea0c3c3b081f10472088c02a855f010a0e2c01c8686810b1174462840a80eb1cfc2da406780ce0ec4562406780ce101c562406785660ae4014873510421bbc56087e100760554526809f00322b14242813109ca2cec1488305099e031c14582230abe021400c882115821bbc0aa8ac516760ae401d8485005204c427280c700ce1b1c3c2861d00ea15044d7876e810b02142b8891d10cd021604287310bfe1e6417e81db10ce0bc422e4085825606ca03aca4d158a121458284e5026227443f088210e6a0aec15c82fb052201d4178822312ce21f416985fe80eb18745268ac509ca0bdc36e844e80db0aa42b24039903e0c6417e803880532b1400c8abd158201b4159815500521024049406d80322af40148ac1012601b448e879d0b4629343638ac5090a0ec40aa87e107f6016c5d2855f0bc201d40428155157a1e7436380190c36077c5d08572810b0c6404285eb075613c45358a5b0266029c145886704320cec27c819281272b1c533834680db0064560806d11e6163c30485a080db2b1400c8abd0d8e2b0452687e102aa2cec2af806d0f0e024c43687810762121417e861b013a140c2b9409d957a077c3cf89bc812708a40aa8ac507f62e9404f876f109a00d43518569019e2e0c0728155158a2e9401d8485048e0ec404f846908e6039c04e8ae1128205f409682f080db2b045268abd0d8e01b45608abd149a1b1c41d406d8a9e2b0456287e107f605545d28b3b05fa18244264029957a006401482b3158229340368ac50052) (q (ReplayFast.packedGroup 6 0x126a20cc0cf142a0e5450b8abf15722aec5028a1109460e7c38b870b15821e6c5308a5716de15444fc85930df6182c487817d0cae0bf43a989e30d0213e40e383f6882f02d41dd8299027e0fec02d884d0b7213e44f187b687f71f84450848708f612043db832f06ca16e42a48377109a272c4cf439f95d62b0214ccabf0f3628445b780b507760f3209fc28b0cb22b043f08abf13ba05f44fc884b0b16059c21640eb932e121c19887b7065e0d941a48548819f2b0455f879b15860e540048a1116de135406787871575033e55f80cf0f022aea067ca67157222841fd8ac3072a00245088a05142a285c5308a5716de13c41e680cf01d6278c1b7847109f2276c20c824915d20a1448c837e81d70e545618a11140a2854251846f157222841fd8abf0f360024562839f142e2dbc27887b706ca0de420c884b09d6031455d84970376157c26740cf894611bc26482b904522ae44508abf0f3611dc562839f0ede00d409f8ab9158a24841ab83870f6e2774067848701d504fe1b283790f7a213427580c51576125c0dd8add027e0a64114846f15562d344f18713047208bc364862b023216943528ab503150a662308713047208bc14c86c90c5604642d2827d082e062c360856689ab2afc2d685790cba260a267c86516561a6a20ccabf107e11f4267871708322aea267cabf0f360d0c0b38a470de22aea075c0eb083d132644987b706bd0fee55f879b14222dbc21b877d0cd61e0c33b83cd0edd0e563218ab884c30d9c1ca83fb032d006600c8abe839b157c55e82570b8624743d0845d04c20732256cac31d9a200c25640e78242274407344339d9a380c1e787ad12d6201454b8e5d11d605ec10c810f08662ca20f8c78103e112462128e5c84cf023472e896b143619b40878b2901f20db41338394891309f44f18488885b1c5c216445d82e60024561440992f60672011c66d0922008a1c5cd331c061dc40f3880508110c5e1c5831708b9130e55f87a116722282058ca4d0161061e16888050f5a2a5c4b58e5d030d0b6e6668abf0032337c16483d503f2357400f891b05b5061e4758186896305343b94491821e085c24843bf877e1262254cb0915a9061e2808adf030e12a2256c667143612a6087849089272b7c254434d92be124a0cbc34d032d12a61b687fd069a3bfc0cbc197165112864af849d8f5a124e333896b07ff04ac50d83ff165112461b6845d81f22ca206bcabf0032337c6668c5b163a1d346ae80d6884b2c7401c88050811077e1b681df02f51036402829081af34cc212405994f6219202bc34b064e016402b80d687a70f4c56042e79582117420642af84da0b9c55382ae891b1fac35e8a78848310e44008240891312ec312869f0aae1faa23cc7a1145d10a617688cd028d10864718074875f2b142148bb4861b299c36685a30841018656080ab147e238c17e8b430f9e155c2ae8061075e08bc525817c822b0c3408a44738cba2202234cac10b1e23cc2634465968a2b4a058c61d0f0a02c222ec90d0d75114e294816d1bde380c4fa8cdf00160dec322815b0e9a2c743b8826b12fe25ac402850107fa100c54b8e691cd6200472e890b13be2a8421c444f90420d42226c805080714a440d816d0f5a100a21cc439136223aa0c1cac3127618ca031cac3090e2eac230841d0bfe060c03188ae878f24742af838d172e067419a8ac30fe21fa43f08201078e2a8c2358982889308040fe4441875a1c140be855516ae083411a40778d462b043f08a3f0e8a1e642c58076887f1a3c187822e887b2b144ee88150cfd01de40f8077114d10e64758b891cd239ac5158619120a1322211ca2b07f10c8e47286d8859b1f2c20641c78bda071a0aace550f5a05544008a2b1cba0704166430382460c8a0f7c8cf1ca9058e71f8ac10c3e058c4b5865b12f20ff203dc93d060500864bf802100f625fa0a8cd3306362af466f815103dd01ee1e4842300f510d64ef83c88523395471f829102a910ce07c842f872a3b943fe401b958a200449887eb0d7a006c2ab827d029a04cc03941b59c7e0b444028e3f15821eb40aa81b50fd5109e68d83c885a707e466f88f705a5039e2a280e6884b10040f3401f8446015400f87cb1271108e4ec89de85a70b4c43f8a8a8637337c58e831b13b2253a200c4010f962a2a210c13b024a047c3d483988837157c56288710a8a1ab43e6857713ba205423085cd082a2e4c40b441785fa13ec3b785570fc510363fa85a9116d10262948a96811b2bbc04681628803316c12d8400880725ac54b8e5d11d614041fe43ff86da044a1fecadf0cda04ac594811306da0e5410b87fc83bf346c0ef8aba87f73bfc10b818887e725ac121ca1b06d9077e475824303bd04b61ea812c87d70a3c09643e78cf604b21eac1b70cf50f461a0867a87930b94355426b8f5a05547348e6b1002397448589df04d62a5a167ca95059d0f1e48e833686fb34c43b843478a1e0df2166c2cd152d096612c89b1068d077e72a88eb171239a47358a2b0c3224145d681de875725fc54d43a98d76241c45b42559c06095214cc60d0d91008e50d866d021e0a6407c839500461ff21ccc775046a189439043978ffa0e5218bceff071d099e4ca83170ff90056008801504cd06de31881b703f10d063a681af0681049e782812681f73c1407d43959e0a) (ReplayFast.packedGroup 6 0x5b4067833d12be199c0958b2902260db450d896b0f5a06d44008434804f016455f80b50cc22b140138bbb0425009e68d8d5d15722aec00c8cdf199a2afc05a865d00b22b0c14d8027157e02d455c8ac100b22b0c3f08389013e197432f88c1157628fc5628483042611f410d8abb157e1974243865f1582230451f86610f3602745b7859308fa2434107875115d622fa107cabb147e2ae400c8a6116de153c2de892f0cc61c1c3d781191396064410786c1074608441264027892e0b2456087e10cbe230451f8661158a298452b847d121a1aec1e48bbb1d9a39fc5338e551aba346c55c8abb0032337c1478ccd05361fcc56484751bde38fc16881bf0dd214a4013815b12be02747728e03081a25ac50d866d02562ca408980cf06d909fe04f8289007a0aba10dc44b0ad9084e68d8ab91576006466f828f199a2afc05a865d15860a6c3f98d5d0676380c56482c91d9a197c56088c11c7e39fc04e8a671caa3b942c7858b0e2e229c34787d109ee22dc6f780cf02da0f24206833d069901665628abf016a0e7423784970906121c32e865f158223046668ab91576006466f8d1b1aba298452b829b059201641e486bb0abe2bac4368919114e218a02ccac5157e02d41ce846f092e120c68d8ab91576006466f828f199a0a6c6ae87f306762b2470184870726197432f8ac1118228fc71f8e7f0a521e6c04e8a671caa3b9453084f1079e0cf42af8aeb114e084c5608e6909762a1434e862505fa26b402c42138f5a25ac280866702562ca4089836d15be23ac72e8a9709ee22c2102c4bb0912149a068cac11c7e098c1e7881b0941031e125890110ed02d65b78abb1a362ae400c80d119be0fac6ae8ac9058e150c05a8c5b0682333458e8c4b004206e40248abf0f360eec73f8529013a299c72a8ee5158a298452b82051a362aec62d801919be0d045648e7f051e14a472a82b305520cec0634205958228fc0dd80c7098611d44508781116602945bb83cd02b2154c28e87b703c906ee56083051046120c5478ac305ba0b842a9878b168227ec19f87e1076e2294253413f804e38fc5608e55100a0c040ad840d152e25ac72e81630a020ff453988eb1cd239ac51584bb19ea12fa010cccd0041031e6f78e03199a09a466f8543158238fc229816d1a620cf4063871112d609f4299850107fa12ec4fe849111d502d655d80491aba2dbc68d8ab9003203445648abf0f360eec66682691cfe337c1f585290a8602745338e551dca298452b8ac11c7e02d415982a90576380c6f7837b0c8a033c0b6833d018e25ac28083fd0cce0ffc55c8abb0a52380c68d801919be0fac6ae8def06f619145338e3f15822afc3cd8b6f077639fc1478543013a39547728ac514c2295c766839d05360b243f98ac9027e0a6c1c48ac512fe0f243b886bb1a62157c48c886d13ba10f4534413f900a100c54b839b0976397435d827d08721c443b240d199be0a3c10287f2819f2ae455d85291c06346c00c8cdf07d635746f7837b0c8a38fc5608269051e02745338e551dca2b1477c8efb072610ec56184c51006076449882c90fe60b941e482f90899031e66f87ad011a0e6c25d8a970d7609f440281d90e220df44bf40b595762ae45608389013e012455f879b16de0eec1a8835f0ada09fc55c837515762b0451f8ac516de154c459883908de2b0c3f08077109a25f441d4049957e02d45078821158a031c3cd862b11c2012417f8ac2818f229c5758ac0816b2ae440e882100322afc5b78ac1016a0edc3c584870f7d02d655c881f1042006404e89730c5623845618aa308de224a04ecab9158a28545028a11013a208455d81bb157e207c40e84a3076214843c5892107121da4243885708e612da04ec2df157e027405683951422285c5b7879b0686031c05a8aba818f2b0c004871715762bac56040b5813a2ae41ca8abf15821f845b780ad14221e6c1a18ac5142a0ec427b8af5130a04f45028a1714c2295c278899d0f0e2bac1e68717018e002414580b509f2278c4e587b70ede1bf42c183690ce626fc4c640b5957e0e5450a8a1116de0274056879b06862b0450b8aeb0e2e002409e8787133a0f343f0855f158a0ec44c28a0505e228d40ea821b08c20dbc1098814813b2afc5088a05142a285c5338ab9158a298452b8b6f09e2033c55d81bb0f36238425183b111422b0404e89850cc22c2c0ac80b507760a6409f83fb082a118c09986a1154e157c4c189690a66031c42d84f906de0bc410a890110ee178204ec0cf15821f845338a1514222ae455d88a1158a0ec450284a3157e23843cd8a1714c2295c5b784f1082e02740678ac1158a28545088ab90762281453384a3157e1e6c50b8b6f09e208a41138225107615e42a782fd01a20a2c32c84d481a32b043f08ab9132e228456280eb00b6125c20f879908de16e42c183870861027655c8a67142e281455f80cf1576285450881bb09460e7c0428ccd19be0b2471f839516de027433d8d1b1aba1fcc19d8e551c0622846f78ac913ea14a458c833d15821f8456283b11cfe3b9453084f10e2e1c2c063800905163b344af8419117a163c45b83c9100a103454b896b1cba286c33680d10d4615241bb852d03aa129c230845b139611ec2408357133e0cba068cc4b1cfe182c0688c5b0ba626541b681971dfe1ff421c88eb0846))) (q (q (ReplayFast.packedGroup 6 0x22f4382804706f21544061847d04162b0c7678c4b18de1f541c9842500721c5c06d808d100a0eec0258a8112d6096414d82630a0205fc3598b4f0c3e23ac0bd836d032e3bfc3fe8ee4808f2afc55d8a3f0e0a021445e82390abe1b544f3847f0bc6177c4688047157628fc38288bd00c6047c0e98229047e1cb411887c501bd018e4878b730e0a157c17e844113ba219c4f189ed0652081c48481c6808f1d6423e8ac309d61f54237871701b60c7c1b883bb009607f4540822913c62b4c396890901be08c2021c15715722aec16f8abf0daa062c3a08041000202f439a82b9104228fc055855f09ca0ec43508713047604bc04d81db0b2a046456187e1042a011c56182b90552208455d8a3f0156157c55f86d50e822ae416f837906ee0d5c2f985510b16010c243809504de09dc26984cd01fa2d845b2404793ce0d942f1804701ba121c230818100c503763a9837301ba0bf42c589b681bb157c10983730305011e561823b147e02ac2af8759117a162c069804301de011c04a82c10462037414583b881bf0a04194404388c2016c1e28af110a205040af404182ae2aec55c818b05be139404f8b0707120204156805115820de41bb82bb0e6a02f405581d1002604bc07f86070206089411980e51586133406f84d301aa010c018804083a3157c51f80ab0e6a0aec16f809f07120a8455f86d516a208b411c83ad0e0a1f5438b80db0776012c54081c58d96093c332828b1212240423240ff95722aec56080ab05be027c15680bd0e6a0aec1c482a1160e0ddc1bc838300a202041228abf0daa062c27283b1002604bc0ac860704562b0c07e80ff0be628d43328b791252231c46788d111de2774438839883171e8455f415f943a288c28f415d9572003400980a50d61055e00c8aba8003055c09984e5157e0ec4055878b080e121c24080c5157213ac2af87a1000206742378b930d3e11dc2048abb0a4228fc4908381066a0a2c3fd8253006608940e283dd06a2062c351803108161254465831c80030ec42038ab901561e2c062848702ae05741d88b9702c2056416a84071072261c0ab878b090e02ac06284eb158628ec55f87a10abe2ae409984e50a42248400081a5035216c416083730516094c1268b5711960c744574001957205840ac82d50a42248455f87a10abe268c055815f0002260c51785df066e083417a415f85fe1c4a0aec15d12420b7c290415d958628ec2af8ab903a204ec10684f3143a288c49e893b07e208bc51d8abf0f42157c27580ab02ba057c2d341d181562afc275855f0f422b0c51d819903a22b0c55f87a115720cfc4d18337015a22841a880771575074656181d11476157c55c813309ca2afc1d883411726197432f83350516094c55d8731060a04341414341957e1e842af8ab913461a7c19b84d1046a02b40a588a106a21a8c42141998332132c2d3433f8abe05cc100431d869626e217ac8a71052057c46141d194762afc3d0855f15720ec4055862b0e1e189416f815d0a4224842ef898300020bfc5cd415d85be148449085df015a260c1a8881d11d9055e1d88157090e1e2a0abcabf02ae0c1c00c8aba82af2afc1d880ab158628ec0ab80191575055e55c87dd1546157c3d08b930cba1a745cb87e103a20b7c290892115760c142e085870b1605740ab82f4860f2a8c5c9819c860b0b7c56187e1147602ac42888a7045e0464476800103b617f217fc2df0472077405288a70882017a17cc4070e990bd611a820d0b250bc649a8aa285330a6456242618cda0982172c4870f1500ae0b0802a858f1b8c0138522857b0584054884e83e7138c0048325057a2b0a0adc5291c0637bc72a89f502b607ca157c6130982230202cc0590536240c35d429b80b20ea20ebc1d70e650a6632982350dc2155c258827c84ff1d9c2ac424d81560bc210dcabd0b46086c076834e84372af42d180ed063908565ab817d146906c60d889c0835706ac20242138e2e2ebc517421189062d02107cac7147623044b6408b9726064200cc01915710096045802504d906ee1bc81bb158106fe4988b91133106ee56187e1094d053e701809c827b2a7c541849c819f09a414d86508143053c09885431a3a028205acb4f02c502766f786450899021648c821502b901ce4ba87131755016647e88ff116d0126562839d00e62c6c40b402795722aec00c8027010a2afc3cd8953015a22843298a0f140628341838a7f14c2295c5b78ac11012012435482fd0ca61e6c2af89830d5e1f543e887b9038e1b841fb84f8804f2ae455d801916de2b1455f80b51582197432f88c1004e1e1c04e8a7f12e628fc2a7813d0dea243c2c08839092e121c241865d15761e6c2af8aeb1306229c0f6886905fa127c4d74027957e02d432e865f1582230455d8a3f15722b1457588a7004e0acc0dd40279572357468d8abb0a86009c62d801919be0d046668b1d157e02d462580210cc214a404e8ee5158a29845338e03019e006466f828f068206fc3f98ac9037239fc59f82f500b1033e6ae828f068206fc3f98ac903722afc73f84f700b337bc09f4027957e02d432e865f1582230455d8a3f1c7e19846668e7f1a362ae400c8cdf051e357404e8a671caa3b945628b6f09e201645618ecd05360b243f981bf1592009c37a88d3167e1d4417a883b0a9e37bc374827f1c06) (ReplayFast.packedGroup 6 0x455e8027157e1b8c3cd8ab9112e15842af806b14762084032892105be073415c82fd10d20a2c0378523158a138c23d80bb1122017413983df09ae22bc13a828d088a0264038407f90d20a2c037852302662b14271841480bf157c5608a3b157a1e6c3718027042a02b402f407181460642037c083064a138c562406b957a18945a940658abe1d4c5ab806480c32afc55c8ac1112e158451d80ab00022af43cd86e3004e1e2c24382df0a4224841c487690abe2d5c13c806b0f362b0451d855f16ae1e2c24387e106f217cc5388061127620740ea871503f901ae1b080ad0bbe1674453875300cb075c17e40618abe09e43cd84b711f6197c0a24047890e000455e8abf0f36157c2ef859d008e157c0008abd0f361b8c0138ac5103a2aec57f8814808f1c5c5178881114d010655f865300022af43cd8ab90c7a15840208061130600244e887d7008d01864a98aba80bf2af42cb8413033e16fa02dc2df013e2c1c1c48b2d11d9011e5c28aba80871e8419b4001958a000455c82b30539010649e8abf02be24ec4c14001958202ac55f8041015a055c55d82df00020e2430482a1008e121c0218abf008202b455d8001055a011c22a82df0e6a2b043048a3f015600241558b51130622f42ea839080872b0c3ac858b00861c5c5738658808f2ae455d82df157e0104056800107120a845838ac1147e02ac45083b1008e197424b883908de06ec561893b1305011e55f8041015a2ae455d8001055a1cd415d82df07120a84560860900a22c1c51f80ab1142062c36a84e50776016c4f68b4d008e2b0c3ac85f3117a071402f87b100e628740dd405b957e0104056815715722aec00082ad0e6a0b7c1c482a1158218240288a3f015622840c586d50762010c561846f00b6118466687130f0a266c3f28b150666019202dc269157e0104056815715722aec00082ad0e6a0aec16f838905422c1c1bb8051048a2b0451f80ab1c7e14a47018d5d19be346c1f588a11bde0dec3228ee5132e0a3c73f84e507620e4c004846f10660ebc23083390e26076458a87f3117a2b242a889f502da3b3c16483c9100a096454b895f011a199c4b58a1b06da065c77f87fd13462b044988061016d011e5a689ed157e01040568ab915760004156873505be0e241508ac10c1201445838245147e02ac36a84e5076211bc5558713162a22f438283ad0aa2071427580070f0202fc1fa4043946a175a000c3b100861e2c56080ab157628fc0c5855f157e010405680430be22d5c1a8837907860b0453880010dc20532021c041157e312c2e185c102ae157c62d8abb158228fc0558e3f157202b4450818b05be1b5468d8e7f1aba13941d8882105760ae439a80bd00860e4c00489830e2e08ec1dd822d036601c403f88bd0e0a1754666806b008e121c06289a309d61102023c3af008e0f6c1f48b7e808f3b3c66f8b1d051e1d343f98ac902da380c6f789f50abe2ae429483eb06f6191477289df0792201412c8a97011a25ac280866714360db40cb8eff0ffa018c72e861f1caa2d3c28988cb11e21acc05989fc80871cd415c8821157e01042e081570abe2aec5608a3f015602b40c582df0daa13941d88ac30fc2085402d815715760b7c0c58abf008202b42af8ac1015628fc56182151042121c021891d08ba1122021cabb157e01042e185c115861a3c0ab8ab915821f8428482df017a0ae4410855f147e02ac05688a103161b542728487018a09bc13b84d3008616e41b28047049a0ddc03f84cd0d4203f411d8b610cb2260a02dc05b17261c4c1dd805f00fe22f438283ad00de2aec36a8ac3136e211c0c6884112761562037c17d05fa11044ee886713c627b420a88cb02660ca422f88b880b72afc02085c30b822b0c3478ac115722aec3f082df017a1cd415c82bb104228fc05580ad09ca0ec4230805b15e20f9421f885d02321c2c32c81db046a0a2c1168003083e01c44d3406b957e238c54287371242248a031c43911d6166c24d404392421edc0fe82fd0e9e04a2020cac1157e2aec36a81571572062c3a0804100021cd415c8821147e0ec402180a50e761c4c11d812f03b6165408c806b058a247422e80630e2e121c23c406b810a055c55c8abb157e1b540c587410082000415c80430e760ec439a812f014a1c4c2ca8ac318963b340ed8119013608ec1ad8af50552357468d8cdf051e316c3a687f3159238fc0b68def147e02ac19d855f199a0b7c73f8e0309ca020c38680790a22104c48e8e5502b6257c031809501761ecc0e08425011a39744b58e5515762b0c6258ecd0e2638fc0558ccd1a36120423d8095089609bc05d827b0f6608c4037849b0d6600c407a806b08722d3c065817b0c323b9411382610952188a042c15715722aec55f86d503161d0402080010572010c39d83b10e6a04bc05287130b2a2b0c3f081db023208ec1ad82bb104228fc055855f05be1394192892305162a140598085090e01cc031841d0ae62bac0e188af0e5607d2042cabb05be0c941458a3f01562afc36a8047081e2192031cabf08c2016c57888510cbe057a023c2df157e0c940f9828b16c5010e55f8abb0daa055c55c818b0e82010400082a91aba346c66f828f18b61d343f98ac91c7e05b47018def13ea1cd44108a3f01560cec6668b1d0abe0b7c73f84e5008608e4038805f00fe)) (q (ReplayFast.packedGroup 6 0x96c00f40cb958610fc56340b9918a10a2019c033157102ae1d886f5158d027615d82bc80570adc015409b81ae2ae201fc03f158d024601382a6802b0ba400a404b80962b1a047c0ad0b71021e01386b480a70eec563403595720ac4563401d86ba014c16f8ac515721cec00e8ab9158a0d7439d80530e26084200ec01d02d612145a0401d98962ae45628ee501b2027c05687631caa337c7018c5b035e2afc190835d16ee0be43288131047635740138e3f158200d473f82e31bde14a41bd8645019633342a9809b163a22cc1c6801f08de2b245618ecd02b605b44b7895f0796018455d8aeb041e1c5c453854d13461fac09e8939013a0074223400180022ca201ac2df15720d740488035158a120c0894035817237bc6ae809f18b604643a68cdf07ce0dec1e886d701222afc3ce80a9004e02b473f835d05c6380c29487630abe191472a826d158238fc11d808f010e116c1c680cb199a11bc58e8ac31d9a0bdc4b7800900263b941e5806115762bac6258717041e229c00f80ab13461a7c24687d90ebe2b2440d803502da257c0ca81c90279032e55f879d01962aea08cc019157502e604880a906ba12641364091812202e439d40d18342034206ccac516ee0d7402982dd01b1044e0548459011e09b2087cd1b1576006466f83ea81f3346c55d801919be0a3a000c113000203e2083c2af158d009e0138ac6804700040114103800212b2080c001062d03fe2618ac681fb000413340fb800210ca07ac001030d03be1868ac680f701ec56340eb800203ea072c001021d037e000829e81bb000418840db8002066a067c173158d032e4a98ac6818f238456340178002005a062c00104e1030e0c68ac6817f0c3c56340bd80020b6205dc1cf158d02de00083c0815712e456340a580021a62051c437158d02863098ac68133000426c409593f22b1a044c001095502164eb8ac680ff1964563407591822b1a039c001011101c62768ac680df17cc563406b800212ba032ca55158d018649d8ac680bf2834563405d911e2b1a02dca5f158d011e4468ac6808324f4563401394fe2b1a004ca81158d001e55f87a102ba0aa424782f309ee02b419b40018002006455d4001957e2b145608001157a009c0038ab9157615843cd86e30eba0f8400983f1047a2b0c237800905be138c0558aeb12661c5c06d822f0f7e0eec31581ab13c6224c02385c50b961ebc41089dd121a031a009cac1000e2b0c2378a1f143a281c53f8a8115722aec2b0800905be000455e86e3004e1e6c3ae8d1b09c6357400983a51d9e010402d8001157a009c0038ac31d9e2ae41d286e30026357455d8d1b0ac200245408a7f140e287c020804680b72bac38b822f0c56163416381850b8a0bf437688350e5218ac13e81e30abe12f429985cb0a3a1ebc27c88210496277422f8876808f2af43cd8b4b15d6246438b822f097a18ac4f181648083380c6f78d3119be0a3c55e854313862b244fa83eb06f61ba42948e7f0f361d741c9881f0cbe3b940fc877112fe2014180825912be199c2e1854d00821fac48e8e55052225ac24988eb1cba2a5c71f4041957a041c082865f0aba207c237879b0eba1db41f085c30ab215340fe837f166200d411a851d0a76081c0fd82b902b21cec0664013800e2b0c2368001157a1e6c1d28ab905be0aa427b836b0ac2228429080ad1242224c2af85df145e09e42ce88a6800f001c0ae82a915720efc1b585611142251405683bd05d6011c3c54007957e2ae456088970ac2001c562806105720aec41080ab00022af4371802709c6004c55e879b0eba2aea009c013039a2c1c2f9805b05d9004e16f8abf15722b0444b8007158a27b44f1848700c20ae415d88210fc228ec0558001157a1e6c371802700ba004c1bc855106ae23b451a860f107201cc4e782fd046a125c4258a7107a613f432c832d15a6020c29285bf0c5607840b38370802739540008abd1a6201046668269014235746f7837b157e2ae456088970ac2380c29486451c7e01743f5881b000e2b1427182df1dca27b44f1848700c20ae415d8821019e1f8451d80ab1cfe337c5838c5b00be1d3458e82fd116a08d40228005159205b43d6896b0a02199c0328013014a265c4f389dd06fe266420a841f040e04cc09a8705058e04e4069887706aa174c080835280cb38fc5608def0e2601cc29d87991d9a24344878c4b09260a5420083aa80bb39540208abf15722b0444b8561000e2b1427182df1dca121c03082b9057620840008abd1a62333413480a11aba37bc1bd8e030a52191406780ab1c7e39fc66f811d02421fd40ec8c4b008a2b240ad805b160e316c2f784470c0606d45a7825512d6187c30c850117122b7c33682610c4620040df899506ca124c0528ecd0e2614ea02dc871158a121c3f08a3b0f360de447687d3109601cc24b853f029608e413e868f026618ac20a822f05161be2003c05d00c2208455f8ab9158215843f08001157a1e6c37180270abe01ac04f8ac1112e28ec0558001157a1b8c01382df160e182402d83770be628d44e589cf05fa01d43a988691232177448f828b158a148c2df84e30266087420a8ad3000e03aa02ec06110422afc55c8ac1112e158451d80ab00022af43cd86e3004e073416f855f00ca2484035805f05fa01fc0208ac101560254030844b08aa) (ReplayFast.packedGroup 6 0x14a400c8cdf046a163c2c98059027a0f9c33d837b01622b0455f8389158a2b8c11a8a85004e1dd41958b710b7e02045c6828b0b1e164c48380d30aa615bc00989ab15560e8c4fb886881a708d43ba8a8516e216fc27789f281632b0c0588ccd0592088c68d8ac9015f0f240a740ab9c7e016c72a8ac1009e1fac2948d5d1bde006466f812d06f60f540fc8e7f1dca01a42a18d31008a2b240a7897f1a361dc2034ce3f00b63954560804f0fd614a46ae8def0032337c15a837b1a6639fc77280690156255c09e81f71592053c4bf8d1b0ee102ae71f805b1caa2b0402787eb0a52380c6ae8def0032337c15a837b0c8a206c5628abd09de2ae473f8ee50712027c0328ae3026e21ac1bf863103f21ddc564816d0f5a25ac32d812b116a199c072836d14363b34055839d08de13bc1e9845702fa10ac0788309130102ae4f98553155621a2034cd5d1bde006466f82b506f6016c55e8081158a13bc6998ab91cfe3b9472a8ac1009e1fac04f838915c638fc294828b01b20c9c2c98a85117a08d4538863103f20de43bb80d31592346c0718203029d013e08b8d5d1bde006466f87f5027a0f9c1bd867b0aae2b1402d8ac1157e0e2455c809f00ca3954772832b1cfe38fc29480e7199a0b241118ac900d2357400c87f5027a337c33d8abf01ce3334164822315922b1473f8ee500b62b041c48ab9013e0194027839d08de37bc1f3837b10e2155c00180511caa38fc29482390b161c4c3a288b315561bcc3508865051603ac0a78e69135a29741858ae480d302ac55f80e715821f845628e7f1dca016c1c48ab9013e0194027839d08de21c42ab800315c60cac7348e6b135a29741a4806901e20d940f288ed00fa25241e58091094a1cbc55e83af090e0c4a055c14f015e031c05541179d9e2b1473f8ee500b62b0455f83891572027c032804f073a11bc2948e031aba37bc00c8cdf027a0f9c1bd864510e2155c00180511caa38fc08b801919be19ec68d87f2822f2b240b6815b12be04ac4b587ad1cd239ac51589ad14ba0d24228831f04e613ac13b84d3022e05640348aab0ca6028c17d899b139a0a1a08bcab9013e03c41b2837702a503c62a982e104b901a608b839d08de2ae404f815902462aac230819110ca11ec24081bd051601a4185825281d7006466f82c91aba2afc57580ae809f006466f87f5027a19ec2ab8ab9013e01445608abf07120cac6ae8ac31d9a039c66682c904462b240758e3f1aba00643fa813d19be19ec5618abf01ce33341648223159205b456087e11d9a14a47018def07ce0dec32288711caa2ae41bb86a300ee1d1442589cb139e162c29f804f173200240488abd015e09140a7812909c21f22075c3630de60aec170822d047603340578aeb0155033671f816d003214a47018d5d1bde337c09e83e706f619140018e55029e091c09440ab85921fd40578027041e170c32f875e80cb208422782a10aa622cc41c814080b72b0455f805b02ae2b0457188e305fa2ae455f809f158a0cac11b881f0aba1f3c2438065157e157432f881f0b861d7a032c23505da0bbc18c80050fb61fa42c9837902fa143445e80d301c210ec46f8647076e047202dc2c502ae2ae45608abf013e2b8c4718ee5158a0064078881d114e1c5c02d8d5d1bde006466f80eb07ce0dec4108ac115c6238c29c8abf065639fc71f8529090e27b43c583b701560e7404383cb00262b0c05083d903ee019417387e1199a2b2405f814d1052253405781ef029d016e02d814d199a0284237839d031e05dc0bc80cd0f42266a02dc01919be03ac33d8d5d00b62b2468d87f280b703c40ab8ab915822afc04f832b1cfe016c32383b717322b0c237838902890476181826c819b2b0411a82ed0fb6033202dce3f0a52380c6ae8def0032337c07583e706f61914560853902da00a44108ae311c63b9455c802700b6019408e80af100a053c54b81ef15de0d444b5806f02a3196c095411d95820b9c487811c81e3055c07888df02c903c600c815f169a121c0ab8ac115c6238c17e8539157e37bc1958e7f1c7e35742948cdf1c06191c1db8b9915863b3c2378497123a0c641bf87f50fe204f411783e70cf606a41bd864502a2006455f814d01e233320a8c223159205b4014895f025605444b5416595822b8c47182fd11ca0dfa0afc15715822b8c2104157957e2b047728ae3065603bc088814d199a238c09d80190dc22afc3c286530abe06b445c414d8032337c16441119a6638fc2948e031aba37bc00c8cdf0f9604f41f3837b0c8a2b0429c814d159205b401483a71cfe02bc4028a970222058a0a8caef152e109c402414d8032337c09e80ef03ed05161508553031d05062378077958601dc563413d8032337c0db41399dca04a209acabf003209e425b413192fe053a010cc5b0032337c66682c91aba026c2a1802082573b3c5618ac51dca0e4c09540c181020e24060412f922e2b0a080cabf158a2ae405b8abb0dae1e1445080ad082100061b381010002085c0c4838e8253380c6f7815b081a257c094412b8cce04aa094c667025104ae12180e482530fcc0724127957200640a8411d859a2b0208cc01703662ae2073c11d01cd044e39e8abe81d700640fc4001800203ac09340e58002039409540d985da119c19340d783622b0202bc057157100e601c8aba803f)))) (q (q (ReplayFast.packedGroup 6 0x6466f8ab91c060c6c5098439169e2b7c30c866d0002188c7348e6b145624141fc82ce80972b04571855f123a258c471831880931ce406d8ac480172afc3d089830c0900160348ccc80072ae40028a7d013e0ab4410804b1cd22b04735890b009a0bf430487eb0fa624c42948e031aba37bc5158905175a006466f853900b634c4005837b0c8a2afc55e86c70f3620041c482df1cfe2b1427180b701f2069c564815b00062b1427183b11cd22ae4583837707120b7c55f801900fa0c5435f81e505322664039848102ea0642001c325051627741898487000603243c285d9014d000e56283b115821f4c55f84971c7e05b42718ee5000639546f785291c0620142068a9712d6196c09587e101fa212c766814b009101362948e031aba2ae40028a7d1bde2b040258a2b1cd239ac4828bad0032337c29c805b1a62002c1bd8645157e2af472a890b1002277c73f8e3f0d52333468d80f904d2069c0ec8ac90ee205b40ad897f100a103454b896b1cba196c77282c9154210e456f866d02560394401836c8097012c55c800514fa37bc04f82ad0576208402882df158218245838e7f1c7e357455f85290032380c56283b109c6036c05b8113018a03e40878739157a068c0d38ac9032605b4014804d1d9e257c095896b15de2a5c40280c90f0a00ec05385d9083501365608abf15721f8423482fd109a212c4e589cf009a27b405582ef0a92052c0a483f7052d02ae46c88d506fd0136234814316862354177404b9c7e39542948e031aba2ae40028a7d1bde016c55e85430032337c698800b06f6191440d809f055a208416f8ac10c1239fc5628ee501b602dc07c8739034e2b240b687ad12d6196c0268abf00321aa4064804a8103201454b8e5d11d6196c56f80f50cda085c1cb80e480b72ae404f82ad0576005c39a80dd1589013671f85291c0635746f78abd0a86006466f8d3100160dec322881b01f2069c564816d0f5a25ac32d8ee5158a2afc3638ac10256012c06480e70075012e71f85291c0603d41c980fa800b39fc55c8e3f1582357455f85290032337c195800512c60b8c023805d1286395430587171bde0e2457a86a30542016c4f68b4d1dca020405d808100b62d344f68ac5158200144b182e31572250c305838915ea0a841bb8def1cfe357412284ef122627cc060828b1a3603e4087804d06f604f43f98ac91582258c2948e030c8a056c71f816d027a3b9402e8019157e011c38b8e551aba337c0558abf065600643d0805315821fac1318871009617641bf40ab829e1eb41e4896b01560b2205dcabd1a62150c3cd800b00a60dec05881f907aa0114564814f12fe346c3b840b1957e00643cd8e6b0fd612ec131889d10e20fdc0a4884a815f2b044b185291c0619140ad8e3f02da04f47728e551aba006466f814f0f5a0f244b58b1d0157196c66680bb0255020600c805b1dca2d344f68ac1000a258c023805d1572250c55f87171caa2b8c1958e7f00ca1e840298e6b0976227c26e88b880cb357400c8cdf027a19ec68d87f3159237bc1f3837b074e38fc55f8529029e01944bf8ccd0ee201a63548d3280b72b04002805d00322afc023871713462b04002896305c6011c02e8ab91286182c1c48af505421a8c6f78019157e1c5c73f8e3f1aba14a466f8e0300d22b14560800512c60b8c023805d1572250c305838915ea0a8435183771bde006455f871715c60cac73f8d5d048a13bc48989f301820a2c68d80f9021e0134189837b027a1fcc564805b0792020400c8cdf0076333416440819a661dc44bf8d471a921d1c2af87a110f101a655e8d310a861e6c005837b0c8a07e41ea8069003234c40fc8d1b0ee101a602289ff12fe05b40ad840d12d6196c034855710e21a7c095814b0fc2212a034cac112c6395471f85290fd6053c772405b9c7e14a456087eb12c639540a78ee4800b2ae453e80048063357400c8cdf01ed0016560805b158a357400c8cdf1572027c002811f047e04f4027824500d234cc0fb8ac9010239a4735888314562a7c1a480e1006214a47018d5d1bde006466f87cb027a0f9c1bd864502b638fc0b683a71caa3b9473f8ac11572346c3b8897f100a103454b896b1cba196c1fe812b0872200c06a8aa10252089411382c91d9a122c1988ccd073a05dc230408180b614a46ae8def0032337c002813d07ce0dec03481f7159238fc69983a71caa3b9473f8d1b0ee225fc0a740698a52380c6ae8def0032337c3e5813d07ce0dec322867b1caa3b945608ae3157e0cac73f8e3f004e1e6c4d586a90c4a15bc66680131a3601943f984bb15920b2413e816d02b60f243a8840d107625ac0a840659aba37bc00c8cdf0f9604f41f3837b0cf638fc2948d1b0fe62b2416480ae809f2afc1958abd004e0afa002cab9013e2b0402d8389158a2b8c058808100b6154c55f8ac115c601a401383cb076e2ae45628def1dca395402787eb0712027c0328e3f1aba14a400c8cdf1c06001409b886b03f204b41ea837b0c8a206c05584ef01a611bc55588b306b221a4145820707c62be42c940d395821fac73f8e3f1aba2b0c76688b512be199c072836d143625ac3d6816d1592346c3f9408181e60f4c1968081015502c655f8ac115c60cac03480270ade004c4d58ab91cfe2b146f78ee500b6395402787eb0712027c0328e3f1aba) (q (ReplayFast.packedGroup 6 0x2b8c55f832b1cfe0f443d0855f1c7e14a45ab82fd13ba0dfc022800500323b944f189ed090e357466f800318b61d341f382a91bde0dec0258e55000239fc1e88e3f15822afc2948d1b0fe62b240288d5d0032337c62d83d10e9a1fcc5648ac509de3b941f38def06f62b045718abf1c7e14a455c802707960edc4cc89391262312c47b8039029d01466998771009a2c7466680a3189623dc2fc85f7096a149c0984045957a34c402280270a862bac56483cb0ade07b4009871718960144169897f029e0e6c25987eb040a12ec3d7806280d7357400c8cdf18b60f443a687f31592312c77283e71bde0dec71f8529029e02bc2b5802080d339ac44d80b080c709940f840518bf227f42f787af120608242d7404d9a661dc42948e031aba006466f83e71bde0dec322815b1c7e05b47728e5515820e2c0aa81e71cba25ac0a7865b04820ff2002c0191dca14a47018d5d19be000c62d874d07ce0aa46f7837b0c8a012c72a8ac100022afc73f83d11c7e2ae409d823f0f96346c03287f31456312c56483f902da056c47b8039100a103454b896b1cba196c1fe843900c60014550404b958200045718abf0006157c48e8ac50096046c08480cf0fe2024c034809715861c6c1db802308de125c026404b8006006455f87a1123a2b04162800115c6258c4718ac50abe08040fe84870046012c0018019157e24745608ae312c63b945628c5b19be0edc1ce8087079600fc0b28ccd163a0442025c04d0096059417e821b13ba0dfc277841511ce04cc0a3827c809b2b04571896311c600647728abf06561e8409d80ef022205346668785035a1882024cabf15720b941db8b77073a0f2c1a88ac3119e01ba011cab9055222845bb82e4800339fc00c8cdf0006316c1e8874d0abe38fc5608d5d157e14a470182df004601345628ee50762026402482e50e6a094468d82a9157a34c4022833b1bde150c564880502da27d454b8259011a25ac32d812b0c36187430a8ccd0002395448e85a300d203b425b40018032337c62d83d11aba1d3419d8ac11c7e05b46f78e0313ea201412c8529152e02344b5865b1cba312c000404d809a0ec4562404d80322afc00187a10abe008c16f8e7f19be316c1e8874d035e38fc5608d5d0a522ae47018113009200ec29082bb05720aa405e8def157a34c40ff80450a8609e43228ac902da013472a815b00d6014400182df1572008c024803b0a420aec15c80bd157a013400c8abf0f42157c24f81cb05be2ae429082a90a52380c6ae800318b606bc00c874d05760ae405e81ff0c8a337c1e880451592056c72a8e3f02da2af42a18d311bde012473f8abf0f420a2c0f58ac51dca026427182511a360cbc402840d150a2a5c4b582991cba196c6668c4b000101ae4c18741199a2c745628ee50132346c128877104d620144b58a970cb63974625800080d3247455f87a10abe2b0408482d70fe22d5c5d4405185be2ae400180231582012401d8521055214a47018d5d18b606bc00c874d05760ae405e81ff0c8a337c1e8804515922af4026815b1caa38fc0b685431a6237bc0898abf0f42157c24f8e7f10ca0c4c17e83e10fd613c477287ad189601ac4b58d1b1012094432d8ccd100a2a64000404d8032157c08a8abe8077006455f87a10abe127c49087b7066a21ac5db82fd0b822d5c0f5871713060694551402385be39fc00c8cdf0006316c1e8874d1c7e2b046ae85291c062b141d8809901b6346c39c833b0fe62b240268023009a2b141d88019157e000c55c847509ee0aa445080ad0a3a11e2011cdef02da01a471f8d5d0032337c0018c5b07a21d345628d1b0fe62b241d8809905be013401d80c9079e380c5a38ccd157e2b0406d8c4b06763b9473f87a10abe14a455c8def100a2a5c12c808d12d6196c028811f024a04ec3128b2f020604ac011869d0d3611bc1f686b7011501466f78ac50762026416f804d007603246668ac101b61ce462581130abe01cc028802310c501ce73f8ac11c7e357400c8cdf0006316c1e8874d158a346c3f98ac90762026416f804d007603241e785291c06201454b808d12d60cec5a3825901b61ce408984e31dca157c55f89af0aea20544ee837f117a162c3c58999023224c40408e550fe2239410d406993ea2af439a82e50ea61554435895703d2201454b8259011a25ac73f865b0006006456283b105ca15547728abf0f4238fc56085291c0604ac3f0805b17260f1c0ce8e5502061fac040405b80322afc3d0855f03fa11e405680d680a30bf41528924804739fc00c8cdf0006316c1e88d5d0e9a2b1468d833b158238fc3f98ac9079e380c5a38def100a09642948a97011a25ac32d8abf0f021e1c2a183b101323b942af848713da278c3c585270e6a02046988e550636095c5098755169e187c5868adf004500ee56280db0e720ec408984e300322afc00187a10abe2b0432987850d521d0435781010f1a20442e481fd0e5227b427c841b007501366ae801919be000c62d83d10e9a2b1468d87f315920cec16f80db0e720ec408980991dca39fc55f87a10abe38fc56085291572380c490891d1232247c2908e5505521cd41288def02da056c55e8d31081a20142a1896b152e312c32d8e5d0002333432987850d5219e43a086af1012172404787af043e26a2000cdef18b638fc5608d5d0a52) (ReplayFast.packedGroup 6 0xa2c2948e0307ce37bc1bd86451cfe2afc3d08ac115863b3452687e100262b045618a4d103e00642af881d026a2af4273833505162afc36887a111b200dc0528717114e22645518ac5034a06a412483b10b0a2df44e3828480270664625801315822b0c3f08a4d09ce0a2c00c8abf0cba2a8c562813308d606a41d8825310520f64457840b00f20d2c46583288027229c2cf800b0b161a9c3758e5502b6333404d8593120a0d141a5895f100a10341fc8995152e25ac0bf8e5d03be0392003c0050002207440f88210032000c2af8ac1157e2ae4415882d104e004c1df82df12b605741758011077a0cd409a800705e20a2c55e820d002a0a8c263840b08d605a2009c827105a20ac55c8375103a207c4108019157e157c560801300360b8c03a836104f200cc55e401b903e2074415882d104e004c5608ab9010a162c4538ac504760e844a2401395822b0c065805d0b161d62002c019158a000442c8487157e207c4108cdf0006316c1e8874d0f42157c5608d5d15720b9401183b707622ddc1d9839d007e2b8c1a88ac3199a1a8c3f08b1d1382312c00f8ac9000a27ec3898239114e031c00d8963009100165608ac30fc22b8c05f80750ec201da000cabf00061e842af8ac115720004571800500260b9456283b716ee0e74011835115861a8c3f0801d15722b141728b7706a21a8c01183b51242214c290884d107203c200ec9c1003a00bc41c806c803b0064002801305ca2b141ce8e7f004614a47018d5d19be000c62d874d1bde012c5608001076e00fc6668ab9163a0f4455f8c4b003e2b2456187e116ee0d4435183b31dca121c57187a10abe270401789fb0e2608e400d809112c2011c68d8020803739fc68d804c80270014560800115c62afc195801900061e842af8ab90072004c00d846f0aa622cc562401b8a42248401d81fd0b1e203c2748ac68027000c55f8001003200e4625855f0f421a7c4d1800515822b8c62d874d19be2ae456187e10026154c772801b05ba2cd41718ac10fc22b8c55c8091003a0edc4508971172e1e6200dcd3303ee006c04d80310f0a266c337867113b203fc3c7401b9aba006466f800318b61d341f38ac90c92064c0008abf15863b343d0832b0072014c00d804b1caa39fc2af8e3f0a522ae40a788a101fe02b456b878100120342009cab90026148201cc01b000a012c72a80011cfe2e4c022800318b6006466f8abf0ca6333458e874d07ce0f4471f8ac11aba14a455c846f08ea2b0c6f7837b1896007c56480390136053c772404591662b1201ccabf0cba197c03a832b004e2bac107401b800a012c0008e7f0032337c0018c5b0e9a0f9c1e88e3f1582357455f85291572380c7348e6b100228ac482890b13be0fe45628ee500362e4c32988b308de11d45618ecd1bde26546258ccd06f6015416d84470c8a2b24094401b957e0cac3d080530089004e490805a800b012c0008e7f0032337c0018c5b0e9a0f446ae82a9000a004c5648d1b1bde39545608abf0656006400187a10abe14a47018ee50036011c02e87170042014c13c80450032312c7728d5d19be316c3a683e71bde0dec71f8529029e02bc2b5809a80373b9468d8d5d0032337c62d874d07ce37bc1bd8e55157e38fc56085290036042c082810d15d6002c55e8d33199a1dc458e845303ce0e9c5008931029d006e7728d1b0a52380c6ae801919be316c3a683e71bde0dec322815b1c7e05b472a8abf1572006c09d87cb134601943298a2b189633341fc84250d6602d200dce551dca14a47018d5d0032337c62d874d07ce37bc1bd864502b638fc0b68ac115c6157c55f801b039617bc62588f7007220140a7840d152e39a440087eb12d6058c54289df0cb62d3c09586b301ce333200dce550036357400c8cdf18b61d341f38def06f62b045718abf06561e842af8e3f0a522ae4701871700a62a8c625802104f206a469983cb0ac61dc4110848d029e00c4384897e808b2afc00c89a30f422b043f5848d123e1552010cabf0656006462587a10e2e014c6ae8cdf18b61d341f3837b0c8a2ae413f8293199a0084004813e80372b045718abf065600643d0855f18b638fc6ae8abd1a62013c013854304f20f841e5886508a607b413f8ccc8027346c3f940058032337c0018c5b07a21d346ae80051592346c3f940059582006455f80030f4200040028abf0656004c029890f0a5a2e4c5674005808a246400289e313da14a47018d5d19be316c3a683e7055237bc1bd86450096395473f855f02b6006c022885b00320aa402580011cfe000c62d874d15822afc66f8b930ca6197432f8aab199a01d45618b1d00fe1c5c2c38aeb1a36013200dcc4b1a36006c69987af00a212cc3f582630976018a028c0271c7e05b400c8ee51aba337c62d874d07ce37bc1bd8ac115c62afc294814f0f5a01ac010896b15d60f2c260865b173204aa00dc0190006316c3a687711dca357466f83e71bde0dec55f87a11c7e2b0429484b508a625fc666814f0ca6006c3f580e715850116002801913da0aa40258e55157e00041958e7f19be000c62d83d10e9a1e842af8ac11aba2ae4022804700ba1c5c0298c4b1a361fcc564806b1cd239ac51580690cae24141fc88f70099011600280191dca2b144f189ed1aba337c0018c5b0e9a0f9c1548def06f6012c72a8ac10002))) (q (q (ReplayFast.packedGroup 5 0xe1424182b3006e0edc1af8171004a1162007cab90566003c411826d0aa6027416183ee8033006455d4029803e2c441364027806604ba00fcabb15822ae40008abf05662af45478013805a00041598029004e007c1db878b09062b12001c0130005009e00980268073004c01f403780260f2a01ac013014100ce0098b988063004c030402f8026017a016c01315c500a600983208047004c0204021802625ba00fc0130afd0076009832a803700b455c401782f6086421780e4802b0234560401395722aec2b0800080131f8438989fb0b05001e2c58744800b0cf44d88028800735741bd80351bdd00060028001104239fc00c80030abe2b0455f8ab9000e004c004846f000a0004410855f1572005c0028001103a207c001855f10aa04d455e801509de2b1200ac0011572207440f8013158211bc00180190abe001442a8135002a357466f8c5b0e9a07dc5648d33157a0a2c1f380071bde0dec73f8e3f0a52006c09d81210fd21fac5628ee51caa053c1ce8c4b00620f8c49c401b800221542378013000e001440e881f104239fc001801b073a2b1200dcd5d0032337c62d874d0abe04d40fb8ac91a662af414585291c060f9c6f7837b0c8a2afc71f8ac10e2a268c0218c4b0bde260c0188ee507c606a4402893108060c8c72a4017866a2484290855311662b12004c017066a248429082e3001209e457588a680132b0c62580190abe005c033833501662b0457185291c06357466f8c5b0e9a0f9c6f7837b0c8a207440f8e3f157e34cc0fb80091592229c005816d02b6162c3538ccd0136164c04a85cf100a243c6388a9700b20b2c5a78ee502c5005e5608ac30fc23b34571881d157e207c00c8c5b0e9a1e842af8d5d19be215409a81f71592005c4b1805d00ea041c0658b990186312c41483d91dca026c4e08209019a08d200bce3f1aba006466f8c5b0e9a207c2af881d026a07dc564816d1d9a2b0c5608ae30a52380c1f38def06f6191455f87a116ae312c004859f0016026c00b8ee50199005e45a813880132b0c6258d5d0032337c62d874d03ee2b2456087e115c60f9c6f7837b103a2afc40f86d10f42157c71f8529021619740508071018606940d4807b01961a7c0298ee501361c0c1e5800910521af40a7894d0172395200ac0050002208400c8abf0f42157c34d8b9311662b12009c007000a000440e881f1042006455f80030abe2ae416f852112420cd409a828b157a139c00b8013074a0224183819d01be0774099816104be0f5c12940139c7e357400c8cdf0006316c3a68001103e157c002881d10422ae416f8521124204d40fb8ac902da2af42738d33066a) (ReplayFast.packedGroup 3 0xe55c800f15760274054823715822b0c3f08abf003a00843d08003004600c401380251306162c01786c3000e1fe2001ce7f1572007c0078ac31576312c55f8ac100263b3471f801919be0034008802d07ce000c6ae867b1a361fcc56481b9006637bc168800512be0e1401e8c5b01521f8401082b3007200dc666812713de0d1c0f780151cba25ac562801709060a244758009100203a452e401b8026312c04d40079572007c1c2800f1576006c054823715822afc56183b7004600c40138ac50b3e001c353828909de015c041816f088500ce55c80a9114100b600c81f880532b1424189750051009600f8ac509de)) (q (ReplayFast.packedGroup 1 0xc55c882305c200a2001cab9001e2aec56082b3157e08dc01e8003000a2b0c01c80350062002a002ca8f0035000e55c80a905660e1400182e306bd) (ReplayFast.packedGroup 0 0x1576000455c8003000a02a401540059572208c17080288007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400400a000000080009000000004000800089000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400400a000000080009000000004000800089000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400400a000000080009000000004000800089000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 84, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 230, 234] 0x4400400a000000080009000000004000800089000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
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
