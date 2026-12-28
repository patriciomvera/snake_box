import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8569236)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x124898)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45288d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10915f) (leaf 0x122894)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x72064)) (.fork (leaf 0x1141a1) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xc157b2f4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121812)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x87)) (.fork (leaf 0x1822844f821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbd5732e4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x104a07) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb4561234)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123896)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x420740c815)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3946686d)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xca58d240)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e636c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x2022043e879) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba15426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd1d9c336)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c64859)) (.fork (leaf 0xf61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f23c)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdf5b724c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xce595242)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbf57723a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdc5b1360)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb6565234)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61d439833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4246)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1171b9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 27 1 5 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1101f7)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x120890)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x2022043f879) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd85a9248)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45288d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e88c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12689c)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda19416825)) (.fork (leaf 0x1762b45582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcd593242)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11d80a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb5563234)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd4da2246)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x10f1a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea394718c5)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe0dba24c)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1161ed)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcb58f240)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x115197) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12581a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc05792f0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdcdb2362)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a433849) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd65a5348)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10f18d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758730c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da39452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227c4e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8d6a236)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x116a2b)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd7da8248)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd0d9a244)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x15629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11e80c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121892)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbdd742e6)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xdbdb024a)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x10a17b) (leaf 0x139842))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb4d62234)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2d452895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd45a1246)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe05b9370)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c678cb)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x11318f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcad8e240)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69853)) (.fork (leaf 0xde1b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c871) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbbd702de)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda19426845)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc357f2fc)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b736c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xced96242)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbfd782ee)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a472869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb6d66234)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd5da4346)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10714b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc758723e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x2022043f871) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xf61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd8daa248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x108a0f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x15a2944682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc2d7e23c)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822e45a899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdedb624c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xcdd94242)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61b43582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5702e)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11d88a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43a86d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb5d64234)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd55a3246)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1131a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea39471865)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1141b9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcbd9031e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61b435863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7)) (.fork (leaf 0x14227c48821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e639c728e3)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x102a03) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11a804)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c436869) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d452895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x123816)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdfdb836e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x122814)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x10e1a1) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc0d7a2f2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb7d68236)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124818)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc7d8830e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xbcc373824e85e71bac377822285e30b3c162812285cb0234091418585ca06120ecc1d914b50bae26c8a6285d308f420f42e391ae236408842df93be296216dc7150e32294c02180d485a70f441e7810c81eb295431980f50c5d0afe4838a6085773a044988e82857310a454d8422856f229c4588a6e8493212412442b393ee090c52d42b194ba1ca438342ad90da21a409442a99532062a153ca2d0e0d0a8e6498ca6853f22cc442429d912a09fa07cca57031e2a6c0c440f381e603e431a41379d6204dc7594283912a0a0a14dcdf3067237d2048c09114a90a5e6e48dda826b38ec09a8e3c84fb3b4c13e42958ebe298213cc27914bd0a1655e84da8507220458a825085032974515870684ff28ac43e425d84ba3b7213ec25d1db509ee495892914dd09e63f587da84d7287c4f6872d148109a63b18a6084bb3b5c09c8ed884ab22541284253944a21f20c7c18f14ad0946459887c849f20444098a6e849b278c4f78a6e8497109455984268493211c088424789ae298a122ca53112a1852121ca57024a125c0be421584ce0852120c125083d08de19b8333024508be19a84fb064d06260c48a56845b002450e899b13da2902115c6e50445089e4028b031011089653189bf162a26ea111c815101e04a210fc50509a50876447888714dd086e17982f50219085e52f820704120856130810c8427296c284808f039d082e28484d28413297c5298207071a04341088288840f294c1c682058102034a101cef91e1105fe0bf8d3e840305fc69e41ff82fe34ea0fec17f1a7107ee0bf8d368297052c62b41f9829631520fbc14b18a507d60a58c5083d3052c627415382a631220f2c153188d07860a98c4483bf054c62141dd82a631020aec15d185507360ae8c288397057461341c782ba30920e2c15d1845070e0058c1a82f305e45e441c182f22f1a0ddc179178906e60bc8bc281db03b45d3417382e62e5a0dac173172905d60ba8b8882a305d45c3414d96f205340a88b6a836305345b341af9496089a087ca4b021d013e527804e832320fc4568878830b0ba4086417f9a66000469a417d830a295a0bdca2512cd016652f828900b20a420bbcb9f174205862da8a58812317240488a5a82bb307c0978c2082a730f461f8127824e295a0a7cc2d152e30ba0a5cc4b026631320a1cc0d18162f8c5498be48017002c5fc8c08801705ec0be81791796056c5de8177175a05cc5ce81610296053c0a9815d0286002c7838f051659002e0058b3a8287050c5a4415d82ba2d4a0a9c15316c1053e0a78b708297052c5c0416182c22e3a0becbdf179d05ee0bc815b01da2fd45fb8be317ca2f3c5ed8bc917762e9c5cf8a8d174105360a68b5502562d5a0a6c14d16b105e65df81311781056e0768177175503b60bc817b02b605440a68b7b16fa2dd45b48b6b16ca2d640768b5682f705d45c5417982e62e620bbc17702ea05845c6417782e62e6a0bacb8300062e120b9cb91025a2e4a0b0c14b02b62dfa0a5c14f02962dba0a7c153029e2d7a0a9c15d02a62d420aec15d02c23c147818b2a82c3002c59c415d82862d1a0adc14b02a22db20a5c14f02962d720a7c153029e2d3a0a9c15302b63c0c7808b2882b7002c59b415382862d120a8c14b029a2d6a0a5c14f02962d320a7c14f02a23c0477f8b2682a3002c59a414f82862d0a0a6c14b169605340a78efd1df62c8a0a7c00b166105360a18b3e8297052c0a68eff1dfa2c920a6c00b1665052e5a08143949e2cf2005ca4b165d00260048ad3001504ee0048ad1001504e60048acf001504de0048acd001504d60048ac30015001e0048aa7001500160028a7f000d04ce0028a7d000d04c60028a7b000d000e0028a79000d00060008a77000504be0008a75000504b60008a73000504ae0008a71000504a65288a4d14d5048e5278a4b14d104465268a5114cd04365258a4f14c9042e503800a820f1cd400541058d16001a07fc689000d03f62ed800681f7176400340f98bae001a07bc5d3000d03d62e8800681e7173c00340f18b2e001a077c58f000d03b62b3800281d7001c2b2800481cf001c2b1800481cb001c2b0800481bf001c2ae800481bb001c2ad800481b7145400440cf89620022065c3a5001103261298004818f094400240c5849e0012060c24d000902fe1258004817b092400240bb848e001205cc245000902de1218004816b090400240b184160002057c2070001029e1008000814b07f400440a383ea0022050c1390009027e09b8004813b04d4002409b8266001204cc12f0009025e0968004812b04ac002409382520012045c0ff0001022607d8000810f03dc000407f81ea000203ec0f3000101e6078800080ef03bc0004075814a0012039c0a1000901c604e800480df026c002406d81320012035c097000901a604a800480cf024c002406580ee0002031c07300010186037800080bf01b4000405d80d2001202dc06500090166031800480af0184002405180be001201bc05d000900be02d8004805b0164002402b80ae0012014c02f0001009e0168000804b00a40004023804e0002010c0250001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x31fa101c1e907ce37920f4c1e907ca37420f4c1df07c6370a0efc1b507c236b20dac00706ba365a003c1e9036a077c0038d4883d30c546c141b583d206d41ef8d0e83d307741ee8cf883bb07141ed8ce4838b07141ec8cce838b07141eb8cb8838b07141ea8ca8838b071418f8c94838b07140f48c80838b07740e28c6c83f30b3c40e8827058a0bfa089c4a702250156253805480a714c4029414d829a07e20bbc14d17fe05dc18c8c1283bb05340ee8203180104de09b831687d30fa418b440d9cfe3a3a205ce7f1d19102673e8e8c880f395c73644059cae39aa201ce19040110066f88e0687ff37bc70243fd9b9237721fdcda11b6d0fe66d18db687ef368c6dc43f583ee36320bfcd0302fd0fce682817e87e3336c67743ef99b633c2005c00b19410fb60058c9e83f32ffc0ee414d83f205345ea41f997a22faa0bccee102f1079676f8178839b3b7c772417382e632220d8c173190d002e0b9800b191505d60d88c6e82e70fb40e681f903ca05d40b98c3887db06c463943eb836231c20bccee302f1097676a825c862f3b0c18b43659d7e0d9209bce9b026d0fa674c8136860b3a5c182431b9d2a0c12100ce2b040107fe71481fe826b389c09a831b1c6904d609a8e4287cf37341f2cdbf07c736a41f0cd9306bb0c546bf41f79a9e07da0facd4d03e907866a581e0863b351c0ef4315800e0d7418e8d45062a355218ec31d1ac50d766b78d7082ff34540bf41c79a26071a0dccd11037107ee68681b4800f0f7c0fd80071a160d7468d4007800e34a21efccf507bb33841edcccb07b332d41ebcca507ab324418fcc7d03d3071463441dd982205da0e2c319063e07a40ee8c31181e071218fcc5b18b90c665fe820397a22f9a0a8cb6502a107065b1815082f3080c0bc81c11ddd05e60bc8ef68407080c18c81c11dd90c660bc8ef4826f04dc75783191d4904de09b8eb8860b0c1475683191d450c1609b8eb68403080418d8e38840304d472341ff83fe0c6c71b41ff826a39120fec1fd063638ca0fec1351c8107de0fb81fd062a35720fec31d1ad507de6b78d7883eb07d40fb83151ab507de18e8d6883eb35bc6bb41e183c207d418a8d5883eb0c746b341e19ade35d20efc1df03c20c546ab41e1863a35920efcd6f1ae505fe0bf81df06ba348a0efc0071a61071e10081c706ba34820e3c0071a5d06e60ff81b906ba347a0dcc0071a5906d60fe81b506ba34720dac0071a5506c60d881f702ea30d40f041b198b631820bbc17703ea077c0e38c3282ef316c62f415183720c140bb81b502a206c418f42d78ce22962153c8c114a909ae19d82a6820304bc0a3811f020104b652e8a2b0e0101ee096808105ae01ea004c00904d503ce0798a5487a7134c53143d189ba298a1e7c6d314b50efe3678a5a877b1aec52c43bb8d722962000c0010e990ee64848a60827304e4507413b827614ea06bc0d714a50ede3838a5c876b1c0c52e422d916208b2106c00104190ece0978100876304b403d40d181a2294a069c0d314a5035606a8a5281b3036452942898512297a018c12b0061062e0c58a56850f0a1c52f4187830e295a0e9c1d314b507560ea8a5a83a3074452d41d783ae296a148c29114bd0a3e1478a5e85170a2c52f43af921629821d6c90d14c10eae4878a60875304ec51d43a7937e298a1d2c6b714b10e8e4828a60874326f4531439f9372298a1c5c4d514c50e1e31a8a54870b04b42cf437f8c5e29521bdc70b14b90dc63198a5486df1c0452e41cb8012150a0ddc437087a29b20bac1cb0376305460b814317f22ffc5f48175179d06ee5fc81ba855b37cc1568df4866b0ca411b8335066206840d18a6c84e709b4139810c82bb1434092815c86d322cc404431f863e2dda0ddc1bb18050c5e18b8ecc86cb0c5c765417782ee2e8a182c30517650d8666e86df19bd0d7e6f988651be902f652f8289017a0a2a1aecd190676345a1accceb19da337466f8cd1154a33221abcda5102e369a1aac6cd14b50a361468a5e86a70494213435180f201dc0be434f94b6143404681ce8697160c52a434992fa25a21a3c227084e2acc212418d831a295a1a1c12114ad0d064e489c514dd087e10f8a62867f14340e7433d89360504237433b94ba1cbc52a41c38b8e18ba0aec49f05d1056e095857282a7022c058810c829f20d4418811082970cd41988a6c81db21f458788788017053c19d814b02a605cc61d815d00162f3c0768bd70386050c5f6400b8386050c0ad8bf1180e002c60e433b98b631920a7cc7718ea0cec0a78c66867705cc61b81e503f2073662d8c6282e7073419d81bb180e05cc0ad8bf2867730640dd8bf9180506ee0b98bef179e05d60a68bd282e705340768bd8829b06ec19d833d02e605d418f814c867b05dc5d2433b860a2ed218fca5516e6160c5ba40079a4a001c693431d9abe00146b0431b94aa38b44608e2e86330c645308e9f13123a7218cca5f1d3a122c74f431794c23b2416f8ec683833ba409d8eea82f33bc40048ef282b703b45ee8179060a056c5dc40ed83820c5c0bb80ec862f0c145db4177973e2e840bb808514a50c566a9823f1aa1073e0e78a5a861329644e6866d0d6d0c1e08d819303190c165d7809117610c0e52f88950aea1f6217fc1290262048a17dc6bd14b10bde4bd896c859b0b3440b8a5e85eb) (ReplayFast.packedGroup 6 0x91642783b8834f1ca41aa41a58766048452b416382c629820b0c71514b102160428160831311ec08a41658942000c091416387722bc41d5415986860eca08ac04302d100f604d8422805700f401540d5814a2952066c9cd138100f624b8a56805700f452e8a310a3e149426484cd0055000646e8000810f225443d405794be0e340ea402b8056051c52b402b80560ecc06a8a59008206940d3814a808329740ac83b70e2a0104274402b94ba29640158713076900ae52e808700ee0ccc02b8719076e0cec52b840f022a05b4015818880af021c03b805702de025411b403d807a14ac52e8a31099213342298449019900ae015823682b30cec0c640cd819a297452c81590242295a0acc3b302c605640b2818b031a00b419d8a55076e22cc38a827f14a60e4c06840cd81aa0ecc11b811514ad010601d8a52807b115426484cd0502297401e851f0a4a01040a28a590e2a294c01d84e9034a069c0a54041886a051402c8a610612015c1658041019a0912165c16d032e295a140c14501aa0ecc11b811514ad03560818236818b233c4f989c080b3296408480588147294c38c803b01a90176017818c80b30e944e68a60807b147c29284c9099a016422d8469007a11a422d82f905fa132426680a314be00fc52e828700ba00dc140871f07da05aa051c4e5046d00f652f82f905fa10d452e8a53018a08dc01e828700ba00dc1658a5d14b210d40a580a302d61c4c1848a6089d7137c0b644e98e261c640b5428185020cec0c440c594b2298427487130e320312274ca59139a0c241d284df00860ecc04a816c818b010c04c405985f20bf41488059018a048c272c14502060ecc08a8a5689c3045c0a283b289bf0b5c53044dd909a021418744db9b2236bc6d883571afa0c72037c0d300de035204cc169013205aa26cc89510f901ee047807a89072fe40a140a5916621e2051c0a501460622240ca570236064c0c54403826604a20e0c22114bd054653081511cf6103425e848082eb070463d8a5718ce066c0ba8c83192d05de0bb840283fb120c0bb81fc826b05dc09a43eb83820faa0fdc48503f5078624281e083eb12140fa43f5890a0fd20d8c1c1036107a60e0817482e707040b94047808e12140e081e91bc506d60e08485008e06d2003c0470382121400341c58382011c0e24203808e12140e0820283bf011c0e0848503be37020eec0470382077467b41438382011c0a143e982a20fa209bc151026d0c160a883048637054418d44078906101a202c483080907fe0bb81fe840305dc70d820089af120c72944d589063952269c84910f1015e0b4805702dd133e09281d689870d646588cba81b31bc4376812881af036454080d683f336940fc8da68983097c132810c897f30343218c0a829b372c14d814c897b3a2474582bb1cde39d225bce8109423a0a25ac8ad11091296446887a891304940c6448784ba0d9413e8178877f1b6c2dd83be87db1c4c52c400b83820fb4005819b18f1002e0d8800a890739241e68e4a838330b453082d7185d05462418a56808f011c0a884a514a615e40e0404794be07040238150890b12142448a5e82ef387c70e848702ee294a0bccee702f1125611e8495083d128649f893d02510e56250849712d50de61ca8378896702442e3832689630a9c457832c88bb117453044af8942125c4b844ad916629521c3c38106f103be01a803080930e1c077837e806700cc02480308307125c23741818306060421344ab931229821c7c239041905de452838f14bd027e20f8427046a027c091414d9ba6379c6fe4143829a050c0bb44a9939a2962253c083081d12960e0804502a11266740893f1d05066e646819b191d0d166f983451be9124e6598cba8923128452b448f900a2c0440344899a8209a46a144879c3a0e4c70f42fb99ba1bb466f40e9981a302c07180e9024503fe07f82fa890b35041108d42885f0134217434d869a048a241cea709423aa2240c3e9063609741b281cd04fa079223fc6db025103ee1d280fb05f503f611380fc889b113419144778f821eec1d54475815202ac08641d594be11ec021828883a7074c54c81d488cf02a4055841088cb06ac0d483e688c310c40c6445d8cd624fc1d14459817a103c0b544578aea056a226c09106fd111e393872d04f510de07a837101e210da1e6c8f1079a298a220c121076503f6092850d02ba2024402823f0942107a07bc0f701fa0e1a21ec12904461dc4405443b94c20eac1d6875b0cd604a20d0c889112609ea000c753000106760ce81a1046d10de496892f02510f1e1e383c114c227341cf4435810a05860b08a5288670cec1db41d994b6075c54781d88553295c1548188886307c40f98a6c885f00d4055813f006110b611d820c884b1c6438a8a530152081a20eca630a120f4c20dc1ab0352043220cc33b06dd105e393870f076d10560c98197046d104e0f783b688230f2c1e4810c82cf059c54e8168881f064c0cb812285bf0b7c53043e784ea09dc08643e591ba237c08843e38eea00021f0c38f112e297a1efc29b1c010f7604180d687b7397c73b43d99cbe39c20fece4f1c4607f21ebcdf91c190f566e78de886bb373c6f1431f9b563702003c0071b290c766c08d9483f707ec18e431999c633da18bccb719990c5665b8cd285ff31ac64242cf98d6))) (q (ReplayFast.packedGroup 6 0x23344cb82f685db3a041dc8e8280bb0bb402e452f9baa379c14d8dfc8a5b28bc459851c8a4f07ac0b542f3822216040ad422b85e608aa290c71314b11476446888486b3170c1ac444d863a0c7a0f3ccdd03ce337a105c2e70415111e52e8a2f07690f8e3aa83e28347102402c81a286cb25ec4b941df9052077a0d1ce791cc63a2473a81a3090d001e003831e84fb2074094419d86ca09f20bcc19d02f10c360ce830c82a306740a8431f888e0c7a1fec44707f90a5e2238296808f111c5e78ca3089a011a003cbcf1946001a0e2cbcf19460712101c44719462f3c226820283bb2f3c65181dc82872f3c0a142a399460a8a005cca3001632bc662425d833a097213ec19d04f9146e2238dc48a33328c6564517994632aa28ac4471b8d0bd645d8581100108ae17a822b049d0e2e53183d115460e2a23fc6d908fd077e4488a2f096906d66518447179e06d418f819f03bd121e0ce8137090d0ee625e81310941056626f83b916320562289c97d12d104564bd8a5f09ba25f408a45118a1a12120bdc491092e05ea285c8b310f9129645984a48a0f13744b4450194c627341cf44fd92f623544b440a18142048a1d9c39d0395045e52d812503b1040e08b81030765067e1658d90833b3b3c2878ed081ab335c06a4105833a067c0a540ff820a03fa0f3c6df03ce296a261ca5b1992335426144fb863207ea195c32b151e0cb20f1ccdd03c6337a27cca5301060e3406b448389062f3a254ccbd19a212a227bc8b3101913ce1ed8d9c89e30434191c08f064513be530897b075513b66d282f11b4d13960dc8ce719f50f5e6d283d71b4d027604e8122864b0c8c55d8324837311340dc41fb889a07ea0e3c44d038d0fce22683f282ff11340bf41b5889a06d2003c44d000d077e22681de89c3048c11b821906211376255848b14bd0af615e828a812b0f84512825081270254049816e894f0c4c1878219094d135e27184e7084504ee273813a80c7018c03281ce89ab0494215428391660a0a264c7150e1912fe459888d10f9124e67580d506c2124a25ec443088a048a17dc2fb14b112b66d288271b4d12a66748cb1062d0596222816488fb11f42558a5e894b2234440416588860592242c12504fd11565158078823b12444cb8434807b047401e4077944a01da229c49f0869113668481ef1a0d05ce0b98c7b1905111e6de82d91b751106324864f025110de46a8a60817302d405c8310819303240608310817f22341f08221017e0c2a102ca53021a11d410244358a0a09021d6ca6107722bf41d6442383320654536435f98ce0bfc64b8c99033631e416743059bfa37fc1af8ddf06b9068e7428304833f067c0d18236882f20fc457887887e31ca41b743ef87e20fbc66e8cdf19aa33245528cc6880f29844e682be880b2234419888488072954223843687db298413d8a6f13a60ee21f4c5090899080610083e883c3080420241b9837207820d8c1b1193505ce0b98c9c87d3135420341f789aa39a209ac1351bf2384a0fac1f5090a07dc6c743dd83ea362a1edc1f51b1104d609a84d683ff385c0ff41ef94b21c8c0f78a5281471c5405143d9820613821dfc3bf14b50e1620b8a5c86b316a41c243538a0a0d4a136c26d06b103661e480d887af20741788827080500064238000848b0f1412243a9816e031c21043a38b6e16841c242ff87d60bfa1c9c3dd14a50e3e1e183c502190d661e1838e857738540ff4031809a00c20bbc177080906be0d281ae82f3396453083db1d1604dc12e817904fa0d941828e851d0e0aec73783d886a3135c708813483a7074c52d4343803a006c0748a53097e2952186ca611cb2398c73d840d07d209740bc827d06ca12f418d43078e522952170c9d707510b5e1ab8a5e8597369455c8da683fb0f5c0fe42a79462297214aca5511660dfa06bc0d714a50a361838a5684af29844e683aa82c3107c05d8426821320f4420811081b30b841088257071d03566768359198e334203cc83f115e21e203bc833094901761e1842c8083337406c8cde8057297c1468aa90515002653084cb097614ac52e8a3100560584004804101aa0b5c03c810914ba20cc0a2838d0432137423d8a59074a040c021812309d2065c52b405989aa399a020c4cd0992091452b400982c20164015852b14ba28c425d84c9098a132c52f8295059601e403b805d14c20b5c0818a59139a0afc255830d14ae20cc0a28a5f107e296452e8009016a048c207849700810026196827f14aa0a9c20b887d0342266c004430d895a21e217cc717130e0ea2165c4c9099a091452b42958a56297451889b5014a2952140c1a50289058652e8a3114a6058213fc497083d058652e8161076909a624b8426848b051c220422187c22234187415994c20b5c1d1405d834a051414a405980b2297451884c9098a056402e88cf14c1017652b807700f2125c213841f013602ec091836f067601741a8415982b2051c52b4159899213340ac41c186522abc19341a5844209a452f414586262a2c186405980b229644e68a60821312a45304059805614ac52e8a310976132426684cb14b2051402c871514a606940848a6107720eb457e8a5f044209fc41980a514a901660a281c1028a20cc0d2887b0212091402c41c1834a042402c8a6107720eb40428afd03820c3213fc38d0625) (q (ReplayFast.packedGroup 6 0x25c096888902ba1cb40828a60828b297c07783b48273024c29582a710f1041613d827e81df050423d804309d2031620a83f2812f295452d8538812722cc52a4039832600e203cca5d054e294c2ad405d8606101c3348248807304640c64033881e13a2018c2a70a5600c441980a514a900c62358a570062295400e800900220a9c2958a5d097600cc52a88b300720a7443c857314a500e652f847b0072025405e4033821a133445980330ae621e2019ca530e2a150c1358a5b011e15a2018c2a70062294c52e855a8063295c52e8011099612ec262852b0a3e149456582a7028a015c08283370672002452a83851166029443e89b5136226bc1f0830b01020434018802314ae050407c833b025900c601a888911262954459814101de00cc018834b024601740998a55044e204c11180f50e5a08ac1278a61125604e202ec4970236107c213823f097a11dc1b4401180f2017404982a7159614ac292851f098a12ec265801114b201e413080af08a2116c2348a5f02ca107c2148097018a121452b40c594ae08dc0828a5b14ba03144598a54818b0a74529803b09d203141db4165828a10b452940c58e522952049c2a70a56149428f84bb0996004452c807914ba0314228845b08d2024c4598a548127295c1308a5f053a294c0a28333066e041410789b5135e21f41f0889311120c2c0428a6102ca2a0401d812302de0e94389870f01260eb4106818c841f029452a40c59596132c03c80c4841b09ec19d822c82df137c336816e82cb13a41d2830909d5031611d820c81232734062407994b2132c25d84c50a562b2c1538165054e14ac26284cb05fa029c1088a5f041e10b4529808314ba295403c84b1014a0c9c4d8809114ae0504207849714ae29541aa834b06fe0cec394818d024a296a0b2ca61139a084452f820f014e069452e8a55070a0a0c45980a514a621f44da89b11126222411083370672295c0a0840f024e146c0b2872d03420fb40b1825709be12ac0b6416594c2273428d888911260edc11681a102ca0fb2062c83f018909fe53089cd09dd05963548138824f29844e68a5d04fe0ae4242812714b60efc158872902ca0f3c35483ac86ab062c09382a914b61ca41aa442d8506295203bca570282126c2b7401180ee084400840778a5601dc52f40118a5620cc00884a514a90046265801300222b2c52f8215085903fe07d80ff0251091e1238a6287132c744b440e194a6020c1c480e101a1161e529838d00dd16160418220892732ec2618cd70925160e456877f100115f60f783b48af71434197457994a6297c021806f08b1154626f81ef008a1a840b443c3878a0f0c23a451184760f0c288431b9d1204de18d8136890f295c0c68161081d05c60cb803b02e1073666481dc833b35ec2a84137826e121c0ce82a7039915de1e0827e8ae70b6419981448ae308dc0a2456f832e012c15443bb8efe22ec400434194b227341dd4139868204e2170c88f05c1091e2828246867f296c092833e8adb20a42b044d58a1a08f426a4269824a09a22b5c0c1016a10822b0c8af10f104e609c8a6e829305242b044f5833613c221fc4f5023610fc21544ff8a0612521d9c4ff076515a652d8505024a073a2b3c50509a9133e52d8505099d159638983b48ac711ec19e41c38e52070a2b0c1470219157e38983b48abb25ec4668972895332c465d84a914b1156e38a83b48a8f13742a3896c834f296c50081a6895b0f6c256455992f625b22abcdb307f9155627d836114b1154e1ab8d7c8aa336441ab844c8a3b28bc28e429380860a4a21ec223087a15fc113451b930a24a41d541ed87ba367209dc1ed0275145633483ac857f19a415f44a9862a12a20f2c099024507360e681e485df14241774441981a110460543e391ae0f8a26dc143059d12b66ce84a79b66146210dc21b043d11fe23f83ba87eb136c744431d8a62146c256831d008213ea0fbc1f706190fce1c684a683eb0fcc0fa417f82fe07d212ec17f07e9073612e81cc87fb14541fe45498a2a376228cc5151bad06c60d8851882e705cc28c45179932145a1f8c3f114b914ce2998a5c8a7314e452e437b86f629721f1c82b07c5150e2a18a5c82b30564530453f86960cec1b843d9878a0f62027c34b009d043e26f810e83f715240fd41a78cfa069a074cc0d181614fc07441a794b6171c0d3454f83de0ed22a6c13f027a04320eec1dd03f5152e51789668a83073c03581d68953150425442f58efe0bd228ec8af0a390a8e15183148a9332c40ee4547919a29820b6c16f150205b20bac1750a2d0d7e1af85168a3736c428d454588ba088a2a1c7290a6515062a08ce685270e0c14941b594ae31ec0cd81b4865b3034605832d01d10dee38a837a8a830d84664453f800a11020b8c17109be0afa29ec41d0356054a29dca2f086d14e639487008a4f0654293427d9b4a369c256827c89b739e40ff8058863f319c52b8c7b03360c7a165c51b0596136a29bcd990a610c1e183836e838f33fc0e345359d0212f474145338e2a0eda278cc970a2d10de4b58b1912cd0c8e26e843712dd06160c284f085df0bbc19145319b5e146a196c13308810c7e16782a286330a8c65e431785460c5a118c23704610b9618c81fb063a0f5c18f4231865a0ca411882e4837333ec0dc429194be0a44542828e85ef) (ReplayFast.packedGroup 6 0x297c52b847b0201060673c840b0635052610c828e8023295c09284970a2202340a4801082f7295c20a815682e3295445d80c280a3295c11d805082df298c467850082d30d840208a5b0006078c091415794ae0634543818e82ab297429083b480d301a403981d082a72974517853880df23540374039855a000c01c411b813a046c091406f939a01ba0a3c2730679051652f847b008602f2018c2dd0a5600c209dc06903a504ce470899712cd04be298831d103a3692093c29b1bf9047e4598404822f0d2c24041078a52041a08aca57092e1222083c39b039504060a081828037006c00a82d9046e0702072c0e701ca110452a40ff836232340b981e918ce2a8464740fb824e297a07cc72906dd03de2b78a5681e7127c26a40e38abe2972061c1c314a902d62ad8a5c815f096c2b140a388f6151a045c3910275022623d832280ff298c14283d280df298c1d38b13073d0186138842e80b720bc1ac4039828a37ca016ca5d0e2a0ed2012c33b0e52073a010c02d06e60dac0108a630a120bac16f802514be099412f841d06ea104404783b100f602145298a5d14ae29645178715007100b6286802d006a009452f8a55005a008452b836b06ea2974530805b14b22734512808f0762021401c871500f6294a02dc4c100b602340308a59144a156a030ca53144a295c09e88d5024a25a40bd84190a9e045403f848680b7289429c8a25024a073c20c403994b2049421983bd067e1b7c0ed40258a1a0084016837306d629745178039005a2974012403987a60f34530897b12d100a605780b1083d009651784fd14c100861b1835b06d60dd401c8029004200941328a5f14ba28bc02d8a5d145e295c0928a59082a01840be8a6112f6295c517839480b703e419d836e807300b401c80af0162295c52e805100b501860de84330af607bc38a823500de103a02dca2f14c210da028c491132e1434120403986d60dcc01c802d14ba28bc1ad837500a20184086805b14b201f40448a5d145e15f41da855b0abe0b6c52980c302d2298424588d512d1016e52f84fd14c1014652e836b06e600e40168a2f14b20d6c1ba857d0ab6034c529804314be13f453040398a7a298a016ca5d04ee09d41b9836b0072295c092802c8073298c1e0841c805b29645158a5706b60dd401c8141011610cc051805b00a200b4274844b0551022e52b80390282117c017403994aa1434515826314be09bc05a8a5706d60d8c2328a5900720e140458237028229844e680e3039206dc13b80b514c2098c52f80391456022c0e8808f011a054c091845f11aa03340b040e3916628ac1978329047e20fc14f83a11112224c159824d0696204c40440cd932e0d92045ca2b083100e6137826314be09dc13a80b514ae05041b18133032629544598039067606fc045834b08be0aa2045c37f01ea088c07e8809011608fc42d81848073295c0a08497007102d6530837514ae098c52f8157028e047c515835b016a20fc4568885112a2964048850d078e091424b83d902c203342438123081e10cc154802d014503365298083022e035c0c682a901c614fa05aca5906d60d8c137826314be055c07b83c514ae047c0a3816f139a04bc08080b509be0eb4494892d12560334439824901e6295439685810e4e089c0aa88150e2e03fa066ca57023e051c05a816f139a040426f83ad125e28ac06689ed12262954459843d053e03cc07d8107034105be1e688cf016903ce4e6812f14ae051c08f84df00fe02d446783ad125e03cc46789cd145608fc48b80cd044a09241f4858114a903ce4cb84df101603cc11140b594ae143424b8487011a02d419440f794561062079c0f701e60d020b2c9970ab9055e1ba83e714ae29540478a2b00f6294c52c87150866055c394833e82af296451584c882ab093c15b82268297159452e409d831a00bc04e406780e2019c0e8406d80ea01b40e841459bea0d141a64139939a0e9a093c4570aea09e208bc15702aa034a082c99705e903be414851c817f297438a83b4816b01d403681da806b238401a402f831a00bc0be4097916603b2049c38912d5021e54e818681030cdc187407992f6010c52f405d8822014e119845280770a6c7004035944a265c4b3403185be27341c5401184860634017809e8013296400884cb09761334295851f0a4a0a9c01881a500f2002423d8473153e11f42248a6114be273401a8a5314aa22cc25f80a510fa26d41f084070126137c3348a57048a0924095810d010202fc18781af029608a40f5805302e2013c2408236806b297c5308087136a0172004ca550062297426584bb098a13342958acb054e0e144598a57014a20cc4da89b1135e002452b84970282297410c80ef076e0ac419d8a5b022e15a4092806b0209002652f828314a621f409c8713016a00d401d8009066e1612004c52b0506294c4d78849136a295c24b81410062069400884cb0976131452e8acb0012043404080bf081e048c0b68481051a026c04b8180816b29744248141070a069427484150442025c0418127016a103a09cc2a707690416207818c81df1c540778a52812f025c4448893108e298428d81a107da0eac33487d305e5025e396822c812729742af407994ae01e401881a5099612ec2958acb054e024c09c8833136a29740a283b514ba29541c2871704a6)))) (q (q (ReplayFast.packedGroup 6 0x9e0468337038100560998a27006a00541088a61024a127c0ae83cd144e044c4b4826b036e021c03c82a5004d00d652987150769009e150802a802b00d400a8a5f144e13f45304015944e038c108850d024a289c00a8027005a00ca013c211144e00b4013403386fa294c021821501060344183841900d1009e2868a27042a009c54e840f14c2086451381b703ee13740904027944e294c10a804306fa049401380ab01521064019813d01d6130401b8a60804f009c0fb8a60806f06bc0fb403382d606342488088804f294c021820706fa13740b5813f027a03ac26081af14c1005652a82110a1a049451380950226298446a81b703ee05f426e8087002a289c05a401594a600a40218023032e0ed403180ad016601540278015005e00dc019813d004e00aa014ca53008608542c381bf0436081c014840f04ca0632019c50d024a05f40e681610a9a00ca125c42308c1073602889668243294c021838d08b20734143817d02420ea2108ca5b14aa289c1f84197944e14e2009cd871b32004a062c043018903ae52983830422081206fc0e7003a0cb200fc1250552065c125401d803e007412f40dd81ba037c13e40e781ce03ac13e4017802a005c12f4233894e154c119406f80de298a151c19d06b9088e449822283ef289c0fb41b598f62f940e781b5062e0d0c07282e4818302040604203840603d214eca2f0e2e25e417042918ffe14ea147c205042206ba074cbe5039e294c18b80e8815f0f040574285850a2952144c49704150a161a58285024a28bc0be808708310a165178a5b01f1082e1e0820a850709c419d8276827704ec068427f839e0c6213dc4a10875065e0cb83b8841705041054279869612440434277945e0dba064c2a3019101be513806e83cb33240f240919456024213ac97b05c625a2139c46d048508ce6c2823283cb0c640f24271824a127c0434233849a08ca0a7ca6113ba20d40a782e3057d09be531850307820f4209cca63119e04e2135c3cd089e13744b4420f906627020f2ccd1019107460a6810e830f0d7407a418187aa083c70181ff03c2060207ace031bfa04d40ff80f4818f33cc52b819b02ea0c640c380c8816f265c2c14019803e00642ac896d14be137403c8219071a149c14382c10586031c05b842b093a07440f2413b80e604ea132c54d14ad098e44a84b4841f083c09341498292297a105c47b0415097e27682d684a7155c0cf82528467129c12f819f833e366207fc2330a2e31ec0e74087810e295a064ccb114b2139407f836119920c5a05cc0c9017210820c2ca2f0309097e6da851884af36d42a442539b6a0ff2127cdb30a91070e1ee81c2849b0f746cf41b987b6070a07fcce90371002e07f800a82e705cc65f424582e63302120c173001508ce24182fe845b120c1f5416382c6295a05dc0bb14b5046e08d8a56845328bc2ae4011811e00420f5c1eb14c5072e0e58a5c835f25ec0d7401b907e006a03ec71500f904e609c8a628447276417c40cd919a03320f9c1f314b906160bf8713076905fe63d80ff02ea088c679817f038e0614114422b845631ec07f422b801632c465f83ef19e60972114ccc1197a0352112c3c10201088e0058cc107dd0886394837a843f048409e83cb02fa121a10dc3a90ad60a1a10ac1ef076907361328214838b07140e6419d833a297a10bcd911b32004a10ac38104be010c10241cd8aaa0732107c3d50609047608e8a5683e7289c071411f9456047a0f2c2d50ae1077610c847b03c906f628182e881d313ec0ee82fb01d1049e6e583d5024d004e1658530801f298c173852b07a10036009800d001e298c16981bc83c707cc0f1420d8472114a0a8ce591cc60c3415381508417098c295846e84130f0427f4201871e12520bec491092e10da043c08702f9060602c818083ef23544b441eb8836087a0f3c8b309a5078e25183b28233046452b40bb94ae0d4c21a80bb0235070e1fb83f9033e36720a1cbf902860d7c18f81c283b30b5419984b283a3138c2738a6c839f120c16741cb945e02d20e4c8ad09b106860d08a60838712a467981b88183048c11b82350626030415c409f805e027c0c641bf8af204f409f8208837b298c295841b041501d66c883570a6d01ae03580750651064e1cb83310655006e046801a82af25ec4b9407f94c6140c03f41198232064c0ab41ad94b602340e78a590a1e142409c41678416298a08dca5b024a00bc267856900d6046a01fc03f032e05aa0b1c125069606b4121843682b305640b183ab09ba059a0dbca2709f906ce10d8a6283630f34227850682930ad40a441af89ba01e414441ad869612440be41a187562bcc1d7418f90fa2c4443d409392f6024a0c1c219052101be0378a62821b265c2a540b1813a0762013c0b1004e0432074c1e301d104ce5178132825328bc04b4113867604b2087c2bb06a203d610081f681e3205c1628a5e8103020c04040d381ea0dc40788128818b03140b5407d94a607bc02180d280cb295c52c8a5d1456297c0a080e308f6043c133857d016a294c021818900fa08540328216821f29745158a5901c6060c52f847b14b205042be80b514a60e3402181890af2026403e810f00ca044c0d981ac825f3664298812f1b4d061e6588315030b120c18f416983ce05a20c1ca5f035206ac10a84d1099a) (q (ReplayFast.packedGroup 6 0xb541e085030282091c0248301058e032c164804701fa045c270404989c604941e084970282135c536818b069603f43e2848d14be11c414580cf059a0d1a01ac141047a03cc03b8027032606ec2078123013605b2002ca2f002e150c0024015800e298c0068497041604a452a400f945e296c52a8538800b001c0a0847b145e021c16a80c505be010c04c803f046e0e340c484df02d61ca428184d701c2103c2708005046a076404284b1009211fa006c00714c60f0475e8ddf14be35ec00a809514aa39640068e09001e00340948a54801f372c14d807f05aa050c0d481ab04de32c46c284e3001e001c00b805505aa0f0411e81e3028e064c2398431012d003e03a814d06a2398c72c8e091bbe33cc6bd8c6703d209040b983ef04ba364452f835707f60a5c1ff81771166361403a8a61033628bc0ba8c7b050a124c0e780fd038e2054407824d008200d415d80591cf610340bc81fd06ba067427d83171992054a006c007002a298c04a83c102ce1194112847308f20b9c52f801702820034281800f024a125c517838109c602fc53080cc817f144423a838706f20e6c12540ad828209a406d824a8153296c0a9409594b629540a9407b9262068200ac2a7002a0cec1b7401594aa02a453182a7000e14ac52f8251009e22cc03d8095196229840458e59024a35ec1e084970282066c6338ddf016603f440a80ad1cde005401782ec815b29844668403015902ce1a58242815b1eec3e081a08153001c04a8141015206540f881148153298c16a8007012a0f04079823d0326140c013851f0a4a125c0dd80ad087e02a2056c077024502a621c8a6c812f298400383c102ba03cc49888cd05aa08f40c98017024a05044bd811502f6068426b828080f7298c003807b14a9025652d82a714aa14e2045ca190445015623c808a802b33cc0f4824102e60fbc12e8a630a563824153829b1b963af46c8835707f60a5c07f83ff092632ec0bb81c709e6129c6f58e010576068c1a8814d00ea361402a8014810f1ca4209407b854e14ac04b407985a20e6403b81190461005e52981ca802b32c40644007802e001c00a8a6300f208f40ae8283009a104415782ee80f32984466810c80d728bc049404f9152222443e40359bbe00d2023c08d00d6074a01ac3df1bd6093c0cf8256802f295452d872904ed001e0318a2f00f2001c53089970a75001e63381e904822f9407f824507de3964530819b19e6364400a8ebd1d22377c7378a55010e071c0fa829b000e297c6bd8357037213cc2ab83ff196231ec0e780c71b0a366429882571bd638040f08047000e297c00a804f006a294c00b8a54808f372c0a68dd303fe379c02c80a91cf2067420681371d123a047418499127a11045fc81c4802f29843af897b14c60b9c296853b029e1244095896906de0fc41e6833b00a207ac20d837700f6153405d4007802a013c5fc8c6717ca03fc658829b0336298452a808703d2090412283ef19e6071c0fa8e6f1cb2364475e8e911bbe31ec0e780c70386011c6e58037052e37ac1ff8e0103c2005c6be8357000e295407c4007999203a4009814d1ba607fc6f38059015239e420681371d123a047418499127a110c0b48441000d005e72c8ddf1b9600dc6f58e0103c239bc5f28a611b2236146cc8017038a3034605834301ca193c25b83d7081214c409b814d07e9005e72c8ddf1b9600dc6f58e0103c239bc5308d91002605346e981ff1bce01640548e79002e1132023c04f14aa22cc530804712f61d7c2968094808f36446798c67033629845f28015009e295404381c718f6073c07f8cb1018e07b40f48241048a0fbc0fa81c317f20a6c7378e591d7a3a446ef8d7d1b0a366412983ff008e295407c404799920074044852f1baa379c12b8deb1c0203d40f081ff00b239e420681371d123a047418499088624f4222844102d207e402340a9806e37ac0c34095829e16044b4815b079a1f2c07e401d98f63644074844d003a364422681b501ce05a2044cbe514a6004c29880df03f5021e0f480ff048a035463d827e806b39645308c6703d2066c6798d91002a3af47488ddf1c1231ec0bf8a5502ea04a41228dcb053600d417b8d7d010e088466484c3038e06e414b83ff02ee2fe426d81e5006e36146f58e01057601640a88351029a04bc6588316810f00d453082f71afa2954094829b1b96319c0f48175048a05fc63d8e091cb2066c67980151b223af47488ddf14a62f940e7831901aa071c0dc829707fe05dc5fc8089006e36146f58d991c020aec02c815106a20534009853101be066c6338cb1038900d652a81290536372c63381e914c205d4122817f18f6382472c819b19e6005475e8e911bbe021c12a82211afa130c0e381b9052e0ffc04a8034810f2fe46798c6703d229840ba8245033631ec5f281cf063203540e38e6f14aa04a414d8dcb02fe382472c80151b223af47488ddf0112070c01b82971bd60ffc7008177010e0aec00980591cf2103409b8e891d023a0c24c893d088232c40e2409583ca2fe426d408998ce31ec0e780c6810f377c704812903a101e651780be80c71c4c223404f945e013a02acc7b039d013e52d853914a900de6c881ed046500d60bb8d9109e6372c7378ddf046636146f58d991c02043c15d814d00b214c473c8017802e037420682ed0635) (ReplayFast.packedGroup 6 0x66016801b000228bc00b806f00620dd4142802b015600ec00c403180620cec13b40318002006c0378017005a28bc1a48381024a008c282817d12d21374014402b945e106200cc8ad000a28bc1a48043024a14140188487092212bc00c880109ba103c11f802b02da00f4178403b80860e0409e8969042a0a3a01cca2f14aa03e201aca2f07e100c6517897b12d100be4568a2f000a1f2c3e288850212056a016ca2f14aa296c07c402597ca31ec6e58e6f033632c40da818107aa3a047418499088a00e40fc8202804728bc4bd8968803f0f24106401b802e006c000852b00dd006e00d8001078201ba00dc001005a024400b8a6305ba008c00d802d003e25ec0308a63004a07aa011c02d050a2954000877f132e008a016c00100de006c00b8031003e29540ae8141050a125c21a823f06a614144bd81250002008c45d895512a6001440a827b0262121c20c40239176200200fc01714be0004144806e8037000452d81710509005e00b8001145e006c52a84550ac2298c420801f004625ec21b8969012609d424883cd02560d4c029820d024a1414003841b004e0cec1b7402794aa22bc13c80c30a8202840eb40258782233424d823904da159c0d2807a8047008c00b8a2f02c9008e000801b14aa1154531801f024a082200fc001002e28bc52a85611082115453188af0036007c4bd896904ea0f342c080250009007e00b8a2f00360594000801f06760dba00fca5508aa298c1e08505092e04940a0856d006a072445780b30486121c061808300d2007c01180d6804b09d40ad87c3031d007e4568497024a05040c88879031e298c16c83e10a0a0f0421a800f090e029c041806d0621006e5178a5b14aa14e200bca2f002e1c541da4017802e28bc00d80011c1229544578417031e03b41f08a5f008610dc52d800100de265c1b7801f067609c415582a1054a114c0d8828a803f364452f819b1b963af45fc8a55045a31ec64184f5048a130c52d8cc91d2235f41158cf3038e06e414b815518ce073c0f28d85006e36640448dd31bda00ec200810f024e32c400e401b82a6295200bc00100de295400088af003e000452a8a5f002e0f040a08a2f031e0f840218497024a141400d401f94b6030c142401b86de0cec39484870afa020c03480b501a1005e000809114c6005c52f825b093629540a08043015e28bc1b7833b0e52296c139804d14b6297c1c680d90292106c08d4017800228bc52a80a5002e000452a8141145e069c05b841902c5005e08281088023297c4bd889504c6210429d80fb04e9003e52d8505024a106c2b480bb0236104402f80b8801b296c0d48541043d002652f837d0305001e025827106760dba002c48f101208fc08e4001800200140f94001800a289c00280070002003c52a8065002e297c021847b14c227340a08009024a143424b800d028204942868497078205840cb81130235003620c802f04860a34006834b079a0e9c1c6821b024602341a780250d960a52006c0170086001c0a08009001e049428684970022027c01281db00e601c42998413071a0342000c00514c2273400381410012003c00b800d14aa006c092850d092e0f042bb81bd047e079c00088b3003e094200dc02d1092211c01f82d9139a0504092850d092e08f40ae80f7004e064c21083cd097a0eb426f8669049204ac100808f038208bc1928415046e0e740b6843908f2006a01fc8b304a2007c1e683a7079a013c1c2808b139a113c1da815713322644537810b075a19a42a882f2803f27340a0850d092e09a401f833b008e0d2c2bf8581003e04441f28514808f03f440787c10f761174069403f8a1a09a409284970166027c07e81310f821eec2a2402d916621e2006cc6703d2001452a8175048a001c00b800f001239640108141033639bc092850d092e33cc6ef8c7b02fe00fc08f8dcb05360b441c08bf909b60c6406a81c7001a2954530897b000a2354003800f001227340a081250a1a125c1e08577037a09a411f82851166202440a811304f604c404f400d9d76003466481e5038600b410a8113052e00bc03c8107022a0ffc01b8deb1c020784023844f078632c40748d87042e05340ff80490a6a103c0d1856b075204d414982a2809301a41c94047828204540cc8497051a0494017850d0202027c060847902be0384056403f800e0504004800f0a1a125c00285290a460d9c1b684630226004414683350229006e0a0843108460452004c00503e629540238a5f002e00145158007001e14345308009003622cc1c68285008611ec0328141119e049424b8197042a106411381ad007e077405880f1050d006e52f804308f628ac0a080af04b605bc00d838d042a1162023c005145629840b24009800a28ac53088cf002e001c00481391232011c53080051456001c0048139124608a2023ca5f00860e3451589cd08d607540d2854f02b100d61f0838104a100566bd8a5f1b220d5c256400f94aa02a2006c729025900160028713088d001653180070782003423d800f000a0894130826705aa07aa002ca63001a29540038525002a0b540078005002e147c1c68497041604940a0847b145e010c29383c10a0611ac2858035008e142c45981410f8a03f4059833b06dd011e02b81450056011c25c80c5010207bc20784330319011e53184971166))) (q (ReplayFast.packedGroup 5 0x14c01383528017127c21b896909ba02f4145802705321082004ca5b14aa1ca400085c7000a22bc00d829106fd00160008003003601bc517800914aa016c1f8800514be25ec4b4839504ea0f3421a812b06de0cec00640058016006c001800107c6295402d8a2f02fa01bc00480050086005c1c183f1024a14141b9836f0676003c1e484c704d61504267821b013a084c2a6400f8006006c14e800114aa016c517843713222664037801700120dbc393833b10520a7c4438a6f02fa010c1c183f113ba04741a9893b001e0b8c095800c801f25a40d781a50afa0562006c3210476106c19f400b8002006c0378a2f0012295400b83f1086e0494282800b08ce0dbc19d800d00a211d2005c01b0006000452a8a2f086e26444cc89dd00162354416820f13c60ed4387821d053d002e0008003003601bc1f18a2f0012295402d8005002e0fc421b817d07060494282836f0676003400583cd04d6144c014400b824a1414005813f001e121c033807c801f28bc1da400b8366014420d4005917625ec4b48275079a23642c082f30f960012004ca5b14aa054a001ca2f016a00241e68a2f00060004037800b145e295407c400b94b6114c15582710831002600d8a2f0022005c00180610002006c037838114aa002452d801f083628bc0038505093e0b7402182590076003c19d84330826002a008ca5f12f625a2005c425040a104402e81030246020c09d4009945e03e2001ca2f0832000400d806f005a28bc00483cd024a22b400c8017005a002400d88d5196228bc63d80010006004452f8a5500de052c63381cf0336004c66483171b9633cc1168c8309e2091424981c7002a0d5c6c88d7b00160fbc12e83fb052e031c6c280751ba637b42008ebd1cde3a4440a880f008213ec0ce801d10820e8c25b81811cb100761e688d911ae0494282838105c610dc179812b042a00340228051040900660028279086d004e51783f08013006c0018a5f12f628bc4b44003839600040378017005a28bc09285050066000400d806f005a33cc1168cb102e6066c5178c7b190613c424981c71b96018c63381cf018e00dc0c281c3052e364452a8bf9001200d466480e90026374c6f6840111aa3af446c83cd1d220a140178e591afa32c46c88dcb1cde066c000801d03023a0474184990a6a24f4220800300820092004c00100de005c00c8467007200b40928505145e0e0400480830055002651784190002006c0378019002e00b401081250a0a28bc018813f02fa063420783a90012008a018c3cb0792010c5178381040a085200cc017000201bc00c802d145e04942828032805713e403e843300d1) (q (ReplayFast.packedGroup 2 0x2984000801b002e000c1c08a55000a01ac52f804304b20a144cb877f09ee028c15e40058006000452a899707760a12001c0050006077c00040058002001452f800301de2952002c0050012006c00b800100de010c12c8a55145e001c00180ef00c2007c20d81250a0a0e0c24f836f067609c421b800b079a) (ReplayFast.packedGroup 0 0xa590006000452b400394a629640e5400194ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800840000044400040000000000009000a000000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800840000044400040000000000009000a000000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800840000044400040000000000009000a000000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 85, 87, 100, 103, 154, 170, 174, 178, 202, 207, 219, 235] 0x8000800840000044400040000000000009000a000000410200040000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
