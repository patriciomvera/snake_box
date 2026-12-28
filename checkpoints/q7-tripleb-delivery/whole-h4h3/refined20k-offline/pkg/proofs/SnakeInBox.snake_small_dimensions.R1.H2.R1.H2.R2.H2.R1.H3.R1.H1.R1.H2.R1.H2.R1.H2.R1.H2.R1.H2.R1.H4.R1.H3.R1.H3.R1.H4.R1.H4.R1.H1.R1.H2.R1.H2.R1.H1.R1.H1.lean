import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x102159) (leaf 0x11f80e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb4d62234)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a29451825) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10416f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39462865)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd0d9a244)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdfdb824c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a3144684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e634c59873)) (.fork (leaf 0x1101a1) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc758723e)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb6d66234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x124818)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xced96242)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c71867)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ba354668c5)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c234466891)) (.fork (leaf 0xf61ac2582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbbd702de)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x102a03) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1d439833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x103145) (leaf 0x6604c)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12789e)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3346288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c48821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc658523e)) (leaf 0x3783f0600bd1742b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb5d64234)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 3 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b857)) (.fork (leaf 0x108a0f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x420740c815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc51833) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb9d6c236)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x10f19b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b9370)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac578ab)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb7d68236)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b724c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c678c7)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbcd722e2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0x104a07) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11a804)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x123896)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1622b45282d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe24e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da374668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb5563234)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3646b897)) (.fork (leaf 0x10716f) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x120890)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x2022043f861) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb956b236)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23bc758af)) (.fork (leaf 0x110197) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d1)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3746684d)) (.fork (leaf 0xee1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc758730c)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10114b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc48831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1171a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbc5712e0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22644b889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10317b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb355f2bc)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c69893)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe25bd24e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e638c59873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x17a2ec568ab)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x15e2444788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc6d8623e)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb6565234)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da3345686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10a16f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xce595242)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdd5b324a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba56d236)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba13425845) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12581a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d1)) (.fork (leaf 0x10117b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd259d338)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11519b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc8589310)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043f87d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb8569236)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213425845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c678c7)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbd5732e4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x10817b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb4561234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4588ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2d452895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cda20cc6571351105639b8b170e5d102641e883f15110fd65198a3d15110fc63ee882e869f0d3c53d43ed88422b4421143eb90ea247448143e590fa082a1efc9bb0cae0f764f089a087b7087c28943d989b229f2157c2af055208221ebc5c114f50f561ff8407014210b4106433185720cc21e6c48d091e1a9a1e3c12f08350f0e53e86e3077b288450643b38c761a9a1d4c2150c3a196c30b439994f6244c5158a5f0ff22244590889287131d441af438390622c7c41a4381942229f21bfc95512ae082a1afc8411076083a1aec9d9105d0d5e27a84d486a7245c48f8a88869b232c1a64351921a241c544434b86920d2c104434f83b2225c1a6c8cf041d0cc6159820880ff01fc382432f8b8229cc061832981d203ac1064317945e288426d431589f21352182c4d505c70d141a1820883b329ec44981d9112d096e42f825a85bb0c74191820c85b73bc47804239847234fa166c2391a790b2e11c8d3a859308e469c42a7847234da111c22318a90a961118c528547088c62842a18446313a14fc223189908a61148c46853b08a4622429b8452310a14cc22918810a5e1148c3e845b08b46144295845a309a13ec22d184909e61168c2284e308b46104247848e2f4a136c24717a109a61238bce84cf091c5e64235846a2ed211fc23f1749099611f8ba2848309045cb422b84822e52113cb87044e08ac5bc4263844e2dd202aca6f00a9097e04c83cf01b9097643a825b923a23e212cc6b115e21aba125c3410411092631a86ae8487084c2de886b0b7108e669980011a6900ae06e802b01c108de4ac895b041508b660e8215183d08a661d8641187908966158ab31859088e62482191895002e5eb800b048a091c6038223178a2f4c5f1800b18122fa45f9422397f22eec5558bbc80170924125824717aa09145e38243177208fc5d58239044a08a411682370446002c77f8efd1675002e0058b488447088c5ab4237846e2d82116c22d16dd08a61148b7e844b08945c7423984722e72125cbd717cd09265f48bf6844f089c5b1821116c9089e1138b66848f2f2410b8bca848b08d41218bb6846b091412382350456089c5c48b8b17062ddc5bc8b7316ce054c5b2424784822e62122c23f174d090e121824104722e6a121c23f175109065c88003172508fe5cf8213174108e6112823517190896114822516f908a6116822916d908b611b822d16bd08de11b82391dfa3bec59c423980162d1a11bc22316a908d6112822b16f50896114822516d508a6116822916b908b611682351df63be459b423580162d12116c22316a508ae112822716d10896114822516b508a6114822b1df23bdc59a422b80162d0a114c22316a1089e1128b59044e08a477a8ef3166108a60058b3e844f088c5a64225844a089c77b8ef51665089e0058b40844b2d3c111ca6f1695002e5358b3c80130024575800a84430024574800a843f0024573800a843b0024572800a84370024571800a800f0024564800a800b001454c80068433001454b8006842f001454a8006800700145498006800300045488002842b00045478002842700045468002842300045458002841f29c45368a84841b29bc5358a82841729b45388a80841329ac5378a7e840f002c5348008840b002c53280088407296c005420194aa002a0ffca53001507ee528800a83f327cc00541f393e2002a0f7c9ef0015078649b800a83b71fcc00341d98fe2001a0ebc7ed000d07563f58006839f1fa400341cd8f6a000a0e5c64d000d07263258006838f192400341c58c8e001a0d9c645000d06863218006833f184400141938c1a000a0c8c60b0005063e2f08006831b177c003418b8bba001a0c4c5db000d061e2ec8006830b175c00341818baa001a0b6c5b5000505a62d4800682cf169c00341658b4a001a0b0c5a1000d057e2cf800682b7167400341578aee000a0aac5750005054e2b88002829f001c2b78004828f001c2b680048283001c2b58004827f001c2b48004827b001c2b380048277001c2b280048273000c2b18000826f000c2b08000826b000c2af80008267000c2ae80008263000c2ad8000823f000c2ac8000822f152c00441118a8e0022087c5110011043628780088217142c004410989660022082c4b10011040e2568008820312ac00440ff8952002207ec3df001103ee1ee800881ef0f6c00440e787b2002206dc3d700110366153800481af0a9400240d585460012069c2a10009034614f800481970a7400240c985360012062c299000902de14b8004815f0a5400240ad84ce0002055c263000102a612f8008814f096c00440a584b20022051c1410009028609e8004813f04e4002409d826e0012042c1330009020e08780008103043400040798216000203bc0ad000901d6054800480e7029c002406f814a0012036c0a3000901ae04f800480d30274002406780f20002032c0770001018e03a800080c301cc000405f80de001202ec06d00090166035800480af019c002405180c60012021c061000900ae02f800480530174002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x162a173c94d0c3e1b8c30b40bd9c3e38744878a7a817729e4539803d017a02ec1738aa50ab108861108398860b29f4279830482bb29f427c8304822708540ae8129022517466f98df50aae174235dc0010fbe1eea1d7ca7b075e217c44b46b98442297a35bca770f3a17022ddc4f30b751ad610a8119022501ee109809300f51ace2e08a768d4b084c04b807a84d70004137826a896b086c46b893a809f012c02789e10d4d0d1e15a825c84a71694129431594fa0d1c18a443394fa287c4a58a0c86af0d5c53e432789060874219832709691a8e1b38ad106d1090e2f786df04851a4e03a806906c91a46035807706c91a361b58aa906c91a2e47d8af912051a1e53a870d15e61c2a0a1c219085e04940d4811b028512b625680e289b7136c53e468589aa29f226ec4dd14f91a0e3848a748d031c1c53a467f8e1a29d233ec0070f5d19ee00087ba8a8b08842a240bf817e29ca33cc77314ed19de3b78a768ceb226453d466f912a29ea336c00104d5198644b8a7a8cb7086c49d4655902e29e2328c21502250f8610d83e08c9f0864327464d842601ea05cc0b914e5030e0618a728c9702ec5394649817a29ca060c0c114e50ba61748a788c8f0844016464585ce29e2321c21d096901c600180708c2f085430b4261800e0982177c2ef14f10bae1758a788c6b203c53c462b8442297a314c81314f1188e5088a7c8c4300245314615941629f2309c77514ed18463828a748c1f284c53e460d941e29f2305ca0d14f9135e26b8a7c8b73084c2dc46098ee229da303c76d14ed1536004854c84fb10cc21b8a8684d31cf420a424184fa090460a8c0d181603c4539424184d22fa45f68bd70481181653b876f16161dca15ec2bd058608222cdc501025e166a301cc890d7a322a2bdc2110b2a15ea2fec05d041917ee4ed899c8b17162c5c244e589ca3b122fcc4e51d8509a61348c028b07160c5d845738ae62efa2fbca790076017c17545f594ea16fc2f145f3933a268428487ff0af517ae4088a788bc729d439f87088bc326ac4d884408bbf124c2418a86864b368c1928da48bbb336c3a18cdc8bb737cc4688df4819729e417480cb05d5176636581c1041e001410645d79a32169468b45d599d2336c5638cdc8ba7368c4218da48ba3236454442ed85da29e22e2c0bb14e5170e3ce876c8b8317b43b645bb852210922dbc12f084516d653c82f185e22a7417645b394ea29f450787110e1116c653c85bf122a15b61af856d041d16be46688c9151116b61ab8a7c8b5709cc21684028b5317042d3ca7301862a7405f44918922052c23045a58f4229da233c467038605e22d1c63f0d4d168601881768b3f19c4339820a8b3b11ac1ff459b892e15422c8c66d0cca082a122ca791366205a11aca750e1a2bf4384422d8c6e1cf4398422990d6219c105422581be2aa4072422391fa2c8c47c400b844a16441118229047e30e4116800b17ae08d45ef8be917e1002e5f4824517e630140058c1a8b2315fc631422598ea31cc2c8822518c9164611f8c35053a0a9414ac57f18c108fe14a859104d2301411f824517e9164660c826918022fe460b8c0d155e302a134c23f17d22fc2120c22717b508fe113823517c1089e13485910b3608fc120858b044d166e2c18bb28b2315cc5e0458b970216645c145899a4a001c69345879abe00146b045859c5e0f4c716450b9d2e11f474c44e58a163b042728ebe8a17142c53e426d9dc2088477142479dd200247754245846a2f941238573048a2f1211ac26d0b0a160c11a45858ae62f0a2c1cbad14ea0f5c5d7457f98ae29dc33a8c588afb354c1498d508af329d450f85778c4e1c122bac63f0f2e1cd22b9cbbb01362ef22b8cd9d1b6236cc6d18da51b2e2b6c6c7443b94fa2844509887d087515be1078217041915b63e388168ad71cfc39e835e8ad30004158826f04d5159e3858a7486730ce44218a7887670ecc105456594ea288438341a194ea07140d087068ac71aac0d98169041d15862ad87530811157e3818a748abb070c54341b38d4e06cc355455b8eaa1d641af455986760ccc10645579be637d44708a7a84970cf41254555933e2c344d3455394fa29044a78a0a818b0d8406283668aa30a4420d454f928e2524105454b8342071c3544549865200e405e45478efe29cc01e80bc8a8711b41ff4541885a10bc106453b94f61f2c4858869143a14d229cca7b112e2c6c44c453785ba0baa29ac89314f514c653b87750bfa1dba297c8dd0a5b238c107447d88fa26f453c4529885e046c2014527885e046c202452380060764107451d850e10b428cc425156a107a289c91912462a22288c28706ee0d8a287c87f0bde23e2286c08504190f9643f83e4805f00bc539450b9d7e3b045118a7a8a13254c4a8820a89f7323c65244f7924a2412275c7c11131136644d8a7a89a71f944f2882e888328d422044cb9d52087475544b3849a0392258c20f0f8e226a257ca35147e1022256caa701bd12ae6e38dda895338ec10d8e3c894f27844d444a19d961282234c4691da912862348ed2893f25fc4be8a88893728ec5188a88890f1b7430b447793c2268223ace79086239ea238c83715e220d2234cecf043e3b42231c7fb1061112e37a86f30415110651f8a88887f063c107443b8de21bbc10541938fba082a0c8c1930322) (ReplayFast.packedGroup 6 0x37ac700456380fa193209fc13f027605842b1489b82022a1a44cc35f041e225e3eb8836912b26bc4dc8a889127276c2d148918ee2394c4438e61111f39c4740488b8fca276441b48878e221c3c2348715052a1284152488593be188243fc429150d1f0e3ee87c3128e19ea43dc73f041d21764dd865713b6268242dc859163a18a62c789e1106517ae2f58b190c5121662c789e11061215e21484850845214e319873d0e6920e653c89b30f96059631a81650ca912c653d834f069a16fc258483588da1242411ca7b0f9628b429a481d945e29ea40bc84f10962a2240ac27514f50fe61fc84dc902729e4237803d05d120460e981d10f4518de31b8734901f277431041f383c207cc544480d88360d84320809b0829202614988c306c107ce0f981f9134120163bd86530eed200e0bc8ab102fd1ff606587af02f11fde33586068feb27942d146678cce198c10547d382a208223dfc7bf0fa619ea32ec3c507410756417883103aa158a32cc65d0cb2082a3f9c1450ca11fc633489e113391fbe1758acb05dd1fb653d85bd145a1e1653d87cb0f091f66107835f0fb220da3f5c6250d011fa63e1867a8fb71dec32f87768adb15b453c47d18e6e2c0c39947cf8f821aea3e4c9410f91141627c85050c291f3632f89b513511f263e286ba8f770a3433647b994fa13e434287b783a6074410447b5829a181a3d9c2330cf104a609486508f6305d455c81768f5f06a40d6820c8f5b00ec0d6817a82c700cc0b186468f5717942dc47a9922a29ea3d1c2c5058e08223d0c94b129a082a3cac94b0f231f7433d478b921e29ea3c4c90f121629e4539846f007a0baa13ac2750f9a29e23c3ce031bce372c6e9478594f6242c29a478394ee194c3bd86128e1b29dc33385f10c0d1c2e21584ed08491c26280812d083515ce73e85728e0f396473747059cb239aa165ce4d1c460b2a381cdf91c191bd66e78de88de3373c6f146ef9b5236fa372c2671b251b466bf8d928b1335fc6cc45878b12161a367cce119ed1af66708cfc8bb3139466545d7996e332a2c5ccb719a1128e2518ca484e309c4640458598d232022bfc27118f515f66348c7a8adf15f42b7870d1c9d15f62c28e5a8adf15bc165870b1c4915be2a487091c1d152629e87071bf514f629e87051bc914f629e87031ba114f615386f51b810a9e14d86f11b550a6e13385d71b29099e29e826705360a9c6a4453d8afa3602133c50b04ce1bbc687450b8a161b9467c450b8a0e1b44671450789ca1b3c66644e589ca1af465c44e58946162c65344a580021f7c41b87f90f75128e14f857f19210a7e138829f18f909c614b827118d5121e00e801b0a9229ca016c00f001a084402682af00590cee19d884910a20ccc2b742db8d8606e42ec42578cc6250c10a863b0c3e121a02dc25700b509ee25284a284c7141c13d42558a7a0952113c22717fa098c2858c12852f089c14b82db17fd132e26584e48e33132c38c47118e221c623c0ce771d0d1dd673a8e868ee739dc74247719cea3a123b7ce551ccd1db672a8e648ed738641cc47699be2381a3b3cdef1c0d1d966f88e048ec337bc70247599b8e37723aacd9f1b691d4e6d08db48e9b367c6db47499b4236da3a3c2c91b1508e668182388e8b341411c473999b233b2394ccd719d91c9e66c8cee8e4732b46614721995e3312005c00b19391c760058c9a844f1c741138bdc8e3b2f645f742479db2091a152ced7048d0a7676c8edc852b3b5c76e423f847e3212132c23f1905002e11f800b190d09061328c6c847f1c7414a82a5053a090411f8c368e3b0994638471b84ca31ba123cedb048d11a6766846889cb3af427247199d7613922fcceb90bf11c5675b85f889973a5426547119d26132a2c1ce910b051c3e74785828ae73a342b945858e1a392a1ccce2b07310b3671482cc8953389c25485851c6912a62548e428e1b1c2c3868e210b0a38c2386c4a91c7d1c2e70587099bee1c1e6f087059b9a1c0e6de86f59b4e1bc66c885d78afa35f2164cd4f05910a8e6a682a28543352c15045879a8e0a6a2bec2a70bae161c6a2857d1aa9161e2c38d628baf35b46b742399a2a08e214ccd13053109e668882788b13343413342a78dde0a9c2c48d0b0bae346a2c4c5891a511bbe67a86e599be1b4666486cf996a1af6651858b991a15fe63c829f84e2319a14bcc1104c509c6285857f053e0a5c6178c0f04e115fe2bf8c5a8a172fec16dcbd917d508ae5b9822a84db2dc4115424785b6091c1368ee6848f091c77742db85b6142c1368ee48a17091c77644cb89963a9c2858e9e8997132c75845838b063a942858e9c8b07132c75745738ae63a8c2858e9a8ae7132c75643998732161471c43998952391a166c2cd0b0a38da166c4a91c890b2e16585851c650b2e2548e4085930b24165857d1ab90b2e2c38d6a859335b46bb42a385460b242be8d5a8593161c6b442a39ada35d2150c2a1054615f46ac42a38b0e359a150cd6d1ae50a6e14d82a10afa355a150c5871ac90a6e6b68d70847308e414d85d71a450a6e2c48d3085330b3414c85d71a410a662c48d2e84f30b2c13c85d71a3d09e62c48d2c84cf0b2413385d71a39099e2c48d2a84cb0994151824118660a6a132c57f18bd098e13182a1053209e461842638afe3172115c2670ae6160c132822b04c6))) (q (q (ReplayFast.packedGroup 6 0x105403c86b4882b194432086a9082a1cb44fc8a75007a062c16d8a70902b19ec4fd84d906f60dcc52c8a87045e169a2bfca73153229cc178820d065200e42d380c101ce1e2c2bf837b090208bc543457f94ee17c410a85ef041629ec4348a9d14ea288426c8815080e04340808a97150d001e53c890b0f82240c240892312322acc1bd837311c22a1c0038ab90afe206c55586549573103c03c86b4956729ec26c8a2114e913ae53d890b09d52abe0288224955727044df8a88881f194420784049553000c1074aa58246194454fc0a1083d2a6600d81231532194254eca7b0f8a287426c42f181a203541784a99822a00f410680d101aa0bb23f1c7e30cf52a5e539822f1461134e48e84d2952b2a2c5084a9394ee1b843bd86049523026c0714a85950a29da547ca8b15052a363cb870c927f24fc5208a14951703ac5394a858f2e1e0a541ca730efe00dc3244a81823a05ea53fc77b0efe05e2538ca7700f21e5c3c1817a94df17c41f24a6d94ca00ac062820c94d7363c6d68daf0ba635ec3684a6994ee1e5c334861282cb19540b281db041d10de194843714b1299e521861494cb03a404780e094c7192c037864894c3322464581b90382083252fc3cf14bb02641b0409f82ee027c0bc4a5b8c8218fc20f4a5981da03bc5434a5781b2083252ac79d10090a5e4c6829685df29e43228ad505dd294e49285ed11f129463c583d3070e240a4ebce810e1e1c52448c219041d15fe3d087e88947149433d422b93d631dc539822b17d215fc27d89c5094502f64eb80bd1c9236cc6e28dad112122f64eb88bc910f275c443456f817a39244f589cd117615bc735476b817a1daa165ce49017a0b2a2b9c9d70ae512a605e84a88e3727ac38d45879176161a133c9eb117627341338d98854322ec15042a391760a8a3a3c8bb0e8d09964f58264848327ac1204271939a27ac138423f93d608fa14dc9eb1176273414d46e5939a27ac45d86e48bb327ac4e685d88a0f27ac4e685068a7b273445d89eb0a790a9e4e689eb11760a9c6df4a4f939a27ac2bf450b93d627342854a3d93d62734251429f93d6273414f429793d6273414b422793d6273411344e593d627342728cd08e47002c391472180161c82388c9d70e21132e4eb84ca8e33275c38c458393ae160a387c9d70e1d1dbe724876e8edb39243b642cd817a0b321ccc0bd1c360e6251dce491ca128ce7248e528a4b09d453d44fd89fa12241e5824f0a4a1532518ca7301d600dc0614a2f825a1942511c28d06c1286e0bb805702f9170e2e18a76943308342a082730801285e53d820b141a1f0429a475b935626c454447578eb61d5c1074a13879e038406f8095009a0822508c0c1153602fa46ac7df11a9283e3378b190cc1283643788710415282e1bc80d1041928266d1833b1b49280e4cd867686f30dc41bc8a8687af0f5c53a49ff85620adc104462993c204fc31449f7948618fc39a49f5863e0c8454349f3923a24124f8c90b11f527be1928d971af2360a4f6c4690e2a12842f3471d8e5e2c3c39646db8db629d2005c9eb0e3a002c0d88c768017099400549eb9856047461649d793c23a824e6c22b14e522ee45d8a7a8bcf3b7c12345c98bce17242dc49cb80d601a405f49c98836107c08b887e870329f4521894f0701271e2458460938b180c63249bd8522122c20d49b98c661b0c3574499893212344d040db81ce036c1b349af85260a444d1c8410c51264e41981b306bd1a46349869101852646521894f1429263660680f11815262e14883c106d526260268982930f251450a428f8cda25b4147898593c220ba4c1c0310c8d260653e8a450c1925fe522850306d5215653c8855135a19524bec48d08c11fae53a873d0fd5189653a873d0c4a159a35cc9b70d7107b621081ed084925be4f08597105d22ae10585910c5a22aa0e4c61103921a0a4b6c28b0cd925ae01a8646838b071435449698a820fb2045c08b0ac5259e27084de9123370c6ec8deb112120c6247883092c713d426f40898112158a4b0c87f0845257e2a0840292ab11d474047bd8f7a19ea4a6ce6d1cfd252e092842f07d91d2e66d874b19b9250643f851887df29d43408afb0d05089e5f4822684db0fbc211422b84da00fc115493b9b06365a49cc99b0c1506c664481b1191524de6f9837d1be924d610687af126700dc40149318b1e083a497c84110b524b6280829106c22b841b648ab846e22aa493c41f159e108a48dce5d1cd909de53d827514d609da48ac2950549244e28184f30c1924266598cba920318cc35781cb0e6d23ce319873503961aba475c3c511cf038c062832891cb060439b48df92b223523a7ccdb0e9e3372297cdf30a5e37d246dc7f90a6906060c481810cc1062e0c7818b0cc1235e2398642831b13640c6853484d318cc13448d58f8219ea276c4ed0856107a160c2c105760822469c0630411232e4188b1d1065231664486c3191522f673484750ee239c474088869177350413a8d4290ff10ac43f48b98f96259245bccdb0eae337245ac3290c9122ce31f89db0b46057c35748918ed21e1c3b58e150eda0b3444848a58e76229231bc73d0c6d091653c87cb048922c62de820a915f0f5c32547e78fce0d72456c617041522ae10586190c2d229e2df835e8faf083c1a687d7118d22963a08a88913b) (ReplayFast.packedGroup 6 0x2d1e4d689d313511b8e37186e70415216e09f885a952f0eb454b4b458c7a185a5a1c5ef0b3d264636c89909683125c1e34b3f81320f141b04741946e1d043984a339a1208cc683423f946608fc55f8c7e847f08fc64b4abf9912322c55f8c76967b36ec6dc886d14f50e861d083a707462a1a140c2810cd92cee53c846b04de0ba21e3c4f5078d262649e89db136626a22f4c159131117962f285e904152ce60d781ab150d2cde1e2802a966b31942c28c93192a06c463b857c966729ec487866096631e9c4918a490c412cb60e4820e964f1f04114867a964b164435347a58b2e1e92591cdfd1bfe176c6ef86f08833278420c4b2190d229ea3d2c7a50b452b1e73f85828edf36b41928a6a8e731e6430347278e721c9c66d8cdd19a62b1c663476d921621a44824057880605f40bb80570a810e661cc876e85430e643b6427984f20a82132c265192d28ce11f8c988edf28cc3b74b1f9466398a164c4a91bf2384a151c2a311760b246c64b1d8546362251dc2a31b0d12a62548a3a859b385c16646c594f614bc36486c50ba108ce1198a729603153c5804ae1826e2b8258dca7301d6030257cc869089d19fe33f8a7490f3218c57c48098a0620223cac8790f291eae36f85bd0f551f3e43387ce82c70ae40b145b789ea16da577c04b15dd0bc61788a78963321242ac88511121283e5078a7a8bd717ac53c4569867a0a342b44b0f816e035c20e47ef8fde29e23e4c8670f91161638d8584961b023407045cd8dae1732307ca410c1d2c2e510860c96131b843054b078cda0822582c7cb14f12c0e70a82cc878729f44ad83c29603082c2c886390daa18aa57ec4730852101a4c0c98114f92bee3cb81d49303218c51086d913011ac64318afa8c57187c30b4167945618aa0adc16702b61ac257dc23715f119fe30c873d0cfd2be65108a718db229c22afca750abe18422e6c5bd0b992bc61e483a09543038455080e28aab153c2aa476b8ed61db2577c14913050ce619b8339150d2bb614f8a3d09f606c463b4aa381c22a8c0724aeb927a27643e64ae99bfa2b9e51d8e1109512b9630386eb8dd61ba41054ae395a623ec4858a7a944f289c31543399b460ce46d24ae18a9e2b6e3e2867a866f36946d1833715b3174c53c47039b462b6c6d242cb8e060b2a1aac3551bbd194e53b865315af1e5c3094ad390da29ea568c5f10bde142244bc91d112d2b36338895313392b263998aff0e61207640e8a74958b10bc0938926942328445394ac18b2226722afcb0f0abd2aee06a820c9573331c2ee8ccf19c90a5e5398be9052d275e73889d69567106c0648422955f21cc43b820a8b9b21dc2e685b893e329dc105844b0bde181a13ec0ed01de09f419445d599d617546638cce8e9f21a44f8474b8e961d3c107475799b61d5c66e4aab94f211ac0524aa5837606fc5434a99812a193254bc3ab150d17de06585f704192a367008e811c2a39c41668a2f9466398250dc2910d19281e04c8a428eff1dec3bf8a0582a21962354c77d138218aa2bfc12d124d14de246841a81531234211400794e61344260852b0a3e145453b80070232281c5008a050a6e0544054860514ea1dfc53d86a911f510de2f885ef041502a60a886510c8211b42f685f10bde1e842938405145e1e5c2a08429086e29d438e80371436026c0bd80a9008621fc1df80e28a6f281c5428a7481cf29dc2f88536800f001c10a8a7709821324267857f14de17c42f7820b01ce1f82538ca45142929a6149868c8fc319ec3ee87e10d19039e2f882150bde082c53d87c50232039a521c367159a0d92286c17d143614322bfc52b148604642bf8a9314e915fe53d821507ca15fc47d4a4394ee29d43708a428a6f04cc08f853714ed290e53b87970e1927e63c588fa8d7702641b3400794ee001c3708a74800f29cc003852b14f621a44f88007023229e435d8a9314e9205602384ac8d7729dc0a886590c0a1dfc53a46a9921629cc53c865988de09d22bfc15114ee242c5398a79007a11bc0bb8a750efe1b84302453b951a29da29bc77b0cb219da227c6e114422852221c6ed1486285220ac00306ee083213ac03d02ed029653c82ad0a6d001e53d821514ee130426885f10bde082c003837f0149039e3e082750b3a29e2052c0a502a2046432840a590d201e43e486bb0f9e09d42ce8a78800f001c28a851f09821324268846d14ee17c410a85ef041629ec05287a1082a29d453b86e10f8a21a403c808302461e5c3c1844301b2083450d877f14d1029653b8a73014a0f5c53a86e1089e01e404181230f2e101406c810d0a8210a43c183291436284411780e6889f04640a88650814b29ec08c840507fe150413a815101b229cc3288123065229dc3768a69014a29d220aca7b0f8a21a420a841a8887109420ac2930cf5039e0738a86881f04ac20d40a594f621a45108a830f1614d2003c52b14ee145428f84c109921344267844f089a110c00383d7081e17c410a85ef041617b45398a7b10d214ec3d087c5143a29e417885350cde1e2c33d829306f60dcc35d8a7914e62a94240820d06522a1c01c864905d60294557440f8232103a003ca770be208542f7820b14f621a4003857f14f621a453b85f1042a17bc105890b12061f042478a73091a12041f5881507a629dc149882506c2026c04c86ed0f2e)) (q (ReplayFast.packedGroup 6 0x2a820b1c04b02c523564a888d48c631a0c340823317d9156e30c8631173904a60e881288713156c1c44c3589860b8c04083fe986728844c84c31800210da016c033005930ae2568c2b01b930be04c80dc985b16943034c2b822e2962614c3d3123a03841948bc1016e0d8a613c43711f5309648e89029847242c4824a2b9456289454447ab91e612c22e5c5cb0f55170e3ce85c316221822372c6e505361bbc1928d789843253c520844e91cb1cfc4724c1f8da21bba5c6c7c10fc5075e5c68224839f075c0e784d8983b233c5074c1b94f20e941744c1994e629e42da85a701ae0ca2584ca7d14422c2260bc329095915de53a8a2d0aed305666d874319b90ea631d83a898271e7c3104c1194ee197c37086768adf15bc25085730bf1205e6d188171b491f563ea87bc8cbb0cfc1d2865c981f18e430b489b880e100c40e889a8eef1e5c3bb4bff99e22ea25bacc7717fd04fe09f88588ccb199431c8b7497ff293c5ff47918f8a251c3c84c098f8a1e4220ac771145e1052603c5831369301649b820d180737cc1bb8df4980326cc4d4493f90c624fa5ffc4fb138a28ca5d9cd8f1b0a15c46cb8bdf14d6375c5d94ac78a26241220ace711cba3a047368ac7136904866f98df5126e10542974115824204525fec7c50a692fee36186cb041d2ece6f58be51c02374c5d94bf78b321aaa5faca2114e907160e581c4831707640c5820e958700bc5614bf394ea208c33081d907fe101c596811d0a821a04001887a97e31b943774bef86f208325f6c11d02f92fae40e83170816101a5f3c849041d2f5e53e84e109ce1372423c73f0e7a2294423820e9767379c5818dfd145e2b9c7388e5d1d0239b448ac7191cfe11a42c189150e2b1c542504bb189c2138c5434b3d903a28b41ff4aed8fba11c202ac59900a90a5e5eb82968bcf2ecc2f34a3397622f5c57644a9967a2ec45eb84a8817b2cf45d980bc84572f5c5d8822a917b2ecc45e48879766221a2b7cb3d17ae2ec4519856e8ddf2cf4377426797622f5c51982668eb32cf43ac44ab967a12aa138cbd704e11b965eb8bb10dc917665eb8bb10bb1141e5eb8bb10a0d14f659e8bb117ae28cc29e4a4f97ae293a285cbd71762142a51ecbd7176228f2113cbd7044d13ee5d884fa89cb2ec45eb84e48e472ec4391400b9762002c6568cc488d32ecc23444a1976612825f2cb3d1b852f8e5d88caa97c32ec46544bdf967a37125eec669136625142534b5f846a2d7a5edca7d09c213a426e4561880e102c26e43898ac20e242044ac38082191a26bca7d09ba2b0c26b434f83920d3a5ecc2ff09592f5636d860490f71cf443d4b81823219425afc6830d0e20745af4035806a2e024f6c3ff1137047430840f3847603cc586410b8806226c1ff810b08050a9e53c83a510250a6e5d88b3d17ae0a6c3778bb5054d26d65d9871913d909d64d98a7908fa26d413a4bd38a022d425e8c9e9091a26725e7c94f0bf51af635e8278979b00f45e44bcb94fa287c5844bc982322f1e23d8176978b26cc4a2899e97871e6436987da978301dc02e8aba977f0b743f74bbd8f962e7a091c123022b04543284bbb94f211ec3224bb994fa21a45854bb78a12106a5dac7031b1d2ece76385031d911c865d88cab0e41175666a85d492f319042818979124d04a608c81289763327c36d8ca0975f1654465405980b208325d6ca2f1ce10d461a884d8975719a42fd47d382b21f4a5d4c6cf0b0d2ab61b48aad06d50a7e5eb8bf9131a0a7a5d3c20b155e19ea5d2cbd7052d2e8e114868a974328ec6cd46df8dba1b7c1054b9f94f6242c26c440f867611c2021c291081d00ee01d804302f52e76338861680a305640a8834a8053014401482ec9737140404c836305260a1c1488329173620ca596c08f16592e161bb88dd17092e6e2cc80e294bb140452e4b998522140452f4b9794ee1b843024b959b4615646d24b939b6215c46d18da516ce360c4248757172309e46728cfa971f368c58c8da4965b0df435149cd80da27324f5c7f114ed27362a08a5a8edf16243b748bb8bc62cb22a4c11907fd04b609686b4895328cc25489eb117627342a48e1284f328cc13c45879466161a14cca3305311d165198744847328cc11c429b94660a6a372ca330dc90a9e51982a6971b16644194b8b852211c245aca73013e22d25c3cb8714f52e2653d83d7170f288429a4b8591220832418c48b10612e0e13f866c9703012c3234b7f852216ec04e841a96fb24940ea4b7b85c60f625bcc63905cd2b064f08ac096ef04bc213406d86d601b41b043bd94fa21a41de4b75929218aa2f3cdd31bda1da43b587710e2211a42f384a10e2a1c3c7408e71145e2c0c700878716e7176c6ef490999d217542ee890896e329d42b5868696df014c1124b6d926e14bc001854092bb11f44ae83fe96d71e2c1d288fb10d229ea479c90115ea23ca5b4c7970dd6082c31c8736916f22dc53a4b679b4621446d24b658b2a20ba5b1c90b12052d863698a84943b1044734493f943a24fa379c8fb0de610da5afc11d07fd1b9e53a85bd0dce18425aec3d70d012d6e3c5890b102509762f8825c94ab1b8452a4b59813a10925abc48b084d2d562ce846b0142101a5a9c2330c212d460978536969f27a44ec83c6969b02345514a9f824e2a7a5a5c2330c252d263bc878f0c25) (ReplayFast.packedGroup 6 0x124c23f82f5075619a42e082ff04761dbe43f8c0c838329dc4f48669165502f653b8c65048208fc3908be3196232fc3938a7513d2331c2ee86d319a633a43a28a7317d20a5c59a8be119762ae46808299054607046788cfb04f22c743b78c9b193e17b472b8bf9131a28cc2eb86cf0b0e36142b88d9d17be1d243ac8ab118ca17b44c68bf91466175c36785871b0a11d42f885ef1c1227a4744849718ee19a44ce8ad1046e39a475a870301792ac66c785d31b2e36b45f28c0a8edf3194120823f17c632c465f8cc719a629d42ee8ce914ee0a5c59a8be119762ae4680829919e233ec13c8b1d0e421c9c3a282a317d229cc3698d7b1b0615c46ce8bdf0e921d645588a5317f2263451985d70d9e161c3b78be518152ac64f48cc2939b03bc65c41c198ca090411f872117c632c465f8727198e334c53a85dd19d21d1453b8297166a2f8465d8ab91a020a641518be914e61b4c4f48cf119f609e458e8cc51936242c64f85ed18e2240c5fc898d1466175c36785871b0a15c46ce8bdf0e921d646648cf10bba31942f68bf91466175c36785871b0a11d472b85f10bde1b4c7048ddf13d23a24148849718ee19a43cb8613134226743bc877d135a2b4411b8e6914fa3ad42798ab117ca32dc491882d04ce174435586a719121d840e0876b18de2732664cd8f1b2e32dc5f28c0a998b3194120823f17c632c465f8cc719a629d42ee8ce914ee0a5c59a8be119762ae4680829919e233ec13c8b1d0e421c9c3a282a317d229cc3698d7b1b0615c46ce8bdf0e921d646628a7713d2330a662ca5317f2263451985d70d9e161c3b78be51817382474486690f2e14ec3f8860715a217bc73482371815330e3348b2a99732ec41ea4abb8bba339217fc25f05fe0c2c176488795760daa05ecddf18ca02f42c482671af2322464588c50372372c4434bc19782329c19445df9912322c53081bd06de0dd42ef42f388f60e9401e82ab0a520b741794ca7850e1a32447c291111d202e1d2803d100e202c457853492df24944b74c0d9762101a605ceb5156103e660680f91815313e1e78c809563395c23a8c4e88ff29e401e83ad08fe0bd2552c7c711ba2e7a2afc1791502157a203c40715621002503c9071232240a39ccaa5041911e604c8c2f0b3211e22f2c5bf11c6283a2a2c81d0a6911e61b08a6d052608641af8832874f11e427183a704621512188c6d30bc9043607680ef194e0ca2085c3c109f20cfc04c8b3f140e031418884ad01da03bc194811b021603fc52c8bb1021a10022f2c5e50e7132de2e98dac964b082c0aa8b24996b16542844c878236321a094c145025132ce53e833f0f7132be04c824d01b932b6031864a8dff1bfc38086608b831e642e04c3b835630ea655cb1f1ce1212e6d1884b1b490cce6d68da314f231943b78dad0b0e36943678849066632a22afc2330abd32a65468506986f1b5461b4be79b4636945b38be68edf35ec3b78a78994f046c0854a6b97ca1c0c5354ca59b2e31e2651c4370e9d3286018820887731ebc59c83b900d9327e4d98c9b0bde17c464ec54f134d326e48588fa98d30f146344c999be637d464bc37306f62a1a649c085124d2f1e01e8bc69923068c63b4c8f881a102c2178a56991b33fc14c471f8e3e1cac306459186fa16423adc8d911c21d6a643c1b902e9321653c803d1835288e279820905c6288a55dc06d00be2aea637c77118dd320e6498be085eb0bd41744b2b93422cac4ce4c6d859a31b2640c34518d131f6047837d06c50b6e16d8c8a8b9316f42e44c7b85c625b41044c799b5a2f9217ac2f50c8931d6485843711f527e660d89f905d131ce180830d0b6931c61e98397120531be6ef84cf1b963ad46eb87111bd611a4700829d1606091c636ca2f13ae128236bc03f007a18d22e4c6d70b9131ae6f98df5180a0dec1b98aa498d302541b048879bbe28240908db10ec22f7c3b58dd70ee237ac4434c6789f632f2631c99d12ba2682630c4fb0bad317e6f98df5126e16422fcc5f90941317636785870ddf1b445c786ee970b36146cb459191c62e121d9c5910765316e6f38c599b5a2f946e94c5789362852546cc891916298410b8bfa910f2a344434c4d945e3ad46264c4f9bbe37646274c559bce2ba2629ccfb04f1314627d8cbd199d295e1b5806d14ad313e6f587690f0e1dac5818771145e31367388e8118971c3c4da4bf7851219b2274c4e9021a0daa447c06d05b922166328dfd164624dc60186ef14c21b44285c50b0b0d1a2e04a80dc8a730a841668771145e223c443444594922212100c48d09121204539844508aa115c4f48a790b6a29dc3348c4b054e204c01e878b07560eb4481868b11f629442f785f1189a29d45fb8923123219a4244848108ae27a42a789a9189e29d4516823316221de432c875b023a087c52c85a90a7208043404c4f8f2e29d433486d30c252fde62784e117622fdc52c822f0eba1d8c32c85a907d2226a5fbcbb117ee30ea627c40710fe08bc0bc805f014e29941ea4c4d94fa08dc5848a7497ef13845d88a59037a029c5fb80de989729dc53a8b60989310dc12d485190a22162623cb5b184917d62fa820e988b0d0c3dd4c439092225a620c58f0d5530fe6ea8de71b962c8a61ec5ed124a308a61dc22f02f130e63bc877d14fe2a2410f8b38986f18f43154bed811e)))) (q (q (ReplayFast.packedGroup 6 0x17962f28a7a93af2a9453d44458f4e11122e0c5c114ed170e2e18a769393218460449758bda29524b9c13315c125c64f38b3092bf2a545394943829611b44be41dd8db607722e4c86b0b910e9e28b83a691bf250c61b46658daa199246dcb6114ed22f643788de911730fc53d48158a12082c58084030daa04745a2480b806e03ac0d6804500e11dde06e8c2c8ed3242c4f947218b3e2682367c0ed01de29640868bb1087a101a2efc66904f116e652c80e08b6703ac40a45399c0237f429c4587812608222b8c59901e212b2250cbb109ad10461198676806b0adc01a43b983a2074c4ff4333829205141044035829200d2183ca4718250bce094834a84f31e5c369860684cf339435e4261923a222a0ebc92118450706183830b01b905be27d858a82d7242c481411787ae284407488af146205ac0b7895e817b070453b80bd14fa29d458486e1144218344ad895913d219a44d089ad136e19a43708a35121610dc3bb8779158d042e5328a6d044a083404a8041041102f653b8a750da602f207fc333165502f653b89e9017a19a44ce879712b6256421b8606817b303405e8a730b6629dc0e0833f01fe121424a810b092a12141e2833f09e6145c08b8b3f013210342dc8aa0822f145c24a8ab5090a0f1419f84f3022e145c24b8495090a0f1419f84f314ea27a4208841711aa101c1b084e101362964130899d12ea25cc4b887310e3a15ac2d281d6822f0ee4206828d080e138425f8a59154202541cf8aef0412051435a410b874e2f6c52c888481ff3ad405e8c0d078a29cc2d98a7703820cfc2798a7513d219a413383a717b6137440e80ff1b9602f453985b304ce0e9c19f81c1181a2fe41138c6518ee15f453b8669048208fc3908be3196232fc3938b3517c232ec2ea8745131a0f1472b84f314ea377c4f48e890522124c4c5810b00da0d846638ab919e20bcc2ef809b0bba1e5c6808cfb1af213ec14c82790e8e28ec6c185d70ae236743678bdf0e92161c3ac8dd70b1237ac65b876917ca1e1c15084a1117a28bc166880b187d03fe46d8b3f01320a4c14386a30bca11e42d28117132616642568c2b01fe043246dc81d067e13cc53a88db05260a1c3cb8669078a268423e85290652181c48588f5106e20bc3fc8599031a038c1af809b1201236e3cb8669078a1a341b0809b120220742f287970cd2181c47a8aa5027e083a442c1a5034608922dcc40709c229621dcc51d092a2ad424283c50d1a13b420f83b914b2323c01b804500e2089407d823d139109862708a59067e0f141b0809b103a1a3453a859f0b7a16e4507875f06ee0dcc34183b917621d0c117823d04c1202e5f4829a894318fc38e89711339099e53b8669017a30341e28a7317f216cc0e0833f09e632c453a89e91d12044428b899d10163194120823f0e422f8c65f872717f2089c59a8be1197617543a28cf119fe0a6415189e90cd2267428b811118ee26341e284751cae0cfc2798ddf1d120a444c5810b00da331c55c82f30bbe17743cb8cfb1af2181c13c8a3b1b062fa42b88d9d04ce0a6c5ef8749196e1d645f28dd9187e37ac3b4878705420b3451787730e2211a414e824715a21282405cd8f0ba6268423e852910160f1419f84f3082e25d44b88b3f06c2026c3cb871c901739a44058b3f01320a4c20682870d4629b4203810d0b4a207446d480b98ca090411f872117c632fc3938227166a2f8465d85d50e8a33c467f829905461d5463b898d078a11d472b833f1bbe331c55c85dd0f2e33ec309827904662fa41158b1d0bae366c3678db10b0e2f7c6c287591b2e32dc5f28dd91bd61da43c3838f05422a3c3b88c8f0e22101c6e58469103a374c14e880b1bce091c6bc888518d9236e25685e50b32264a250c4a11cd2275a3fdc7fb11b50f8e1f183e902fb05f454d817a807f00fc2f54c0d838230f453b4c0b966a2f82558cdaf17c916ce53b89e90cd22caa199c9b30ce632720e0ca79017a29dc53a85b3017a29dc53a81c114e60ccc3348a768b6729f45848a210dc2244c4a2847b0a5229cc1d2803d190a19143348a7314f20e9453a8a7d0dc216cc1cd8bc08b67151c508847f07ae16ca23fc5470c250cce53c847b074a00f43228529067e13cc5e083a50da6151c3cb8612852f0ca455041f5823a1a020e0ca7713d219a459540bd996229d453b8297166a2f8465d8be918ca070464d85ed17f229cc4c68a330b1627a464f890b12060f4c120823f0e422f8c65f872719e208e42ea8cff05320a8c05e85dd0da6339467d8279163a174c3a983330a522ac41e985ed0a02125c18c882d185e12b4334879703ea2a2c07487f508fd2ac66c78d9b1b622f7c3ac86690f2e302c4d0861317ca26dc4d687791b5a144c6cb8a251b0635e44008807173623845cf472b94fa08dc584447f8a82249a199c9e908fa19a44d042ff87ae28420e0c0bd14ee29d4369872b08fe29dc05e8a7514e6070436982ff1b1e35ec67885dd19620a5c59a8be119762fa46328a5317f22634519858b19ca33ec13c8d831b2e090411f872117c632fc39382390e8e175467f82991476366c3a48b9317be1d6404c8a7908f614a428087971816184c5f282331b5a0ccc6d18da5192230a405d890f12051cae53e8b0907862ee44ac872b0e4a10dc121859f0c0d11fe3348a7685ff29e423d803d0906) (q (ReplayFast.packedGroup 6 0x1a0434383d70466284407185a9018628c406d80310762016c02a43b78dd211b429481210916174c6c78a750bba3194120823f196232fc6638cd319d2002c3938c7718fe015c5b1892517f2089c2be89f319762ae414c82a30eaa382423a8ddf1cae01744c684550f7619a41db85bd0456175c35e8b1d1b3636c43ac87610ed6326c2f881cf0ee2372c236866909162d8c49189191c1211d453a86d30f2e17742478e57193617c40e78453046e2be44d48b47146a26dc54487790c25114e6ef8eb517fe2eca1dbc48b16c60f4c27986e914ea1b4c485848f16c1016e02d83b6839f39a450e88d51029015e539848909021ba42368a750da61e5c24783a700ae050439e86330e6e026c0e7848b091e24942cb8afa839f1b3c1e280e30b3219a40d940578dd20e9c19f848b09e61224240846d14ea1b4c3cb890b091e1b3c0e7833f1216114c1c683950bc613cc374846d091629d4369848f00ad073e1e287bb0cd22d842df81cf11ea181a5b0c46d0a5229d402b81d9141e05640a88b2d04122d8404a85e50d45178e1eb8a1080af14a40ec8a0f165a2d840c785e30d0208cc08e805696c30d7c10780030b1e0834419837714d123ce40e8a2109ad1ea63cb86d311e50bfe59a835f1196163c1a684b1141e1ea417f46ad966a0d7c3564933980a31ac4994561903a28842b04ac7867e2d82495c3d70185172e4958597173a172c563882e973b1e74495859703a92de614987e5167d0dae14988a906d52d861e286ba8acb0f5c2b24b5d8d921aaa59ac5bf18391ab6465890b0d5905960c6816509b12cc654c87a2839f0d7c0e7437386ee0dca57dc66915f513de2f684f6964f37f41664b07963a366a57acdff05992b7e245848f06be2b7c0e74ae183a601ea56fc35f07a61aec52e89d70526083c567c58f10652b1e3ee8666954b0e6c40885ac8dd32a9453a87ed0dd2123c53b86d3158d073e245883108e2163c0e7820e958f26cc334853b0a9e26a2479c6330e7a23ca44cc35f1132163c46548ad8cce22b255acaf50e6d1ab62c784b082d305a435646bb89f21aea552c2010dd11a1e369887b0d0d2a6e2c58aba939318943f5823307ae1712153c667054e082a287c91d04ba143c3d089c9041529c60e883568b47074c1ab42a78b2a1e5c2d142a594f20ad41534295852a0a924e6ca810c21257617187bb0f7123ce39b8af510a51b0655c8c528d7f1afc3608a8891a7251c4e448858b1e1a9a407c2270af91ce66d88a468a670cfc29946e994ee27a43348b2a8c3700f41d2864a8a7337b437a85388a7f2524374861b0c5e2e72299c4f30d09127663c8ab116ce1b443ab8ba886e70df41b98738890b1f0408142fb85f62f6202ec45100b9102e33385c2870b036414183628223095c08842818bde10dc3338b78834b24745b141a3812a038a08bc04700e104463e48436821b37b470040bf808a1502030caef160d017602e8a7514ee02f40308a2114e225644ad88d280c329dc3348a7514ee1b4c2e0849d00ba203c4f489a108fa14a42998a7714e629d420584e1097e207428b80bd0222043402e853314ea12742058a7313d2268423e852914ee2b7c28b80bd02221034080842d04fa0e5c1cf838f017e2a843368aef142201a403087af041205141f1410d88060474086848514b21b4c49781a50346221406f8005070a21ec29f410d8806046408e86d315be145c4f4892f0f2e184c1198111072e0e7c1c7890b096223cc39e81b30d0216641eb8117095a260c03d810d05020822469c4370ed1226e04c8aa08a7f2d74508440b94ee19a424e853315be101c20583d914ee29d44f48c63023229cc21781110a2e09f4369840d15be1e5c30982330a7d221653981a50f2e06740d180df01ca184c1c28233139624d2407ca7714ea27a4334899d04f2203c4ac895b086d203e53b866914ea1b4c2e0849d14ee125c33489e9134211f453a86d30a661e5c3098233017a0174539899d09062b3c56f8111079209ec05f8acf080e257420581190a7e0f623d5cc89037a322a25bc5890ba631e205fc6d30f2e184c119827914e62b7c28b839f071e242c3368a8f0c9202fc25b854100620f5c03e854504121f0410a84368a7f29cc1cf838f0cda192405f803111a512de203881d096e138452d8a590d4e1abc2cc815f095a1eaa299c05d017a242c612449d80ba29dc334849c8a6317bc3b4449d93d226cc4d04393903a0f5219aca4b101d09ee07480ed01d62732081c90b173e03f6579867480bb29dc3348a7714e629d407e8a79074a145c01e811100ba27a4595405d88f62eec6428103072601743698a73074a00f406083d70c9208bc2a3847b08fe14c444d85a501c221fc03483350a8103f653c8a73007a29dc05e89e9022203f45398a7908f631ca07ecb2b14a630943c5847b1776040c02e8649046214cc29f827b110a127202ec0e900ba03f40768cb88f231e442cf42db85b6322254ac81d173d25b6203842d065d1e066448bfb19151d1e58f8e7108ea3a043c08c4a86930d244b6474582722c9a2adc9530dba156a151c745054508e611c82a288d308e43a3429d88d20a7214ac46905291d665ef875894ab2f7c6ec4a4797be375a132c26517c508fe11f8be28533340414c49f3992a2f82455c92518510c461888a768c630fbc31846e38dc622aa13cc27914ed) (ReplayFast.packedGroup 6 0x9442a6474d82961ebc0d3474b8bd208222bbc5bd0aed1cc63c685ae8e5f29f437083bc8e4329f43708a2109d502a609780a8883b034c057841c8dd329f43708b0a8d9f2b9c62d8dfc84ef16945a5426381ee098c13b46cb8dc224fa2e6c5ef0b991b264da86bd0b051b0e49085ed11f11af67348475129903f6258834d01f90f9e1f384248d5b2154452464f9216240a31ac4f316fd18862f88437045219ea2f9c053049a152a2f1c78d0c250f8607783e0876b049405443b18e5e2c5439842638762098c1da4107820e01c22ecc4f31379127e24f897a8b9713d45bb449188de12422b2c4f916f5010e27980428ac303a45a6454b879e30ba27dccb119762a6c53a44eb8c1a2cbc305448f81d22c3223cc24d01320f1453644538cee2bdc30944439b1e1d543a68da31b4a2d9c6cd884914761d2c14ccce5053110fe0a1820c881b199c13c440392b21c821e6c59f11be082a1dbc59f16550e8e01e83a50c910a7e5398be9053d0e4e00d8019003a24d21c4cdb10eb10dfe5d485dd14e90d2653a85d906910d3e2e98d7a869317745d442ff90062a045a942bb960a18d214ec7cb10310a3e47b860684ab32d456042538be60e0a123cd8f0ba6307a115c845108d08863cb82330c25080615a865c83bf04ec29741dd869a1b242d741d78b1e2d742d741cf923e292c3d38620838f0aec1a441a1853a091a0b4c8590b1e05a20bdc5ed03ad040604780e2805f123401740db86fe110a017c02f0401030608d8403014605ea017c02f14ed015653a873d0daa1864340405193ae1794107402f8dd200bc06d8101034a01542368a75091e0e6c028838b0cd229cc24584810912015c1a587690062260c13d80c10b3219241eb88cb036608cc110879f0ec60e245af410181b61ba4017805508da29d424781a5123a0e6c0288a7309161204244805704f622641a582ff042e2b0c1c940db80ba1ba40178a7308da29d402a88f301b613d40e7848f091605042e5891d034a1224240827b074e040433484571846015c0d085a50eba07241eb8a1107460e1c3b784ad01c208bc2cc809312560a3c65041a183661664256838714220f5c0d086af038e072e0e58680839f1b6c3708684820329d4479813d034a242c1c68395142212b41eb85990ed20d3c0d0875d0ebe0f3206dc48b14ea23cc24786ac80ab29d4247848b0f52247444c85bf119e1cfc2e38c2309d6090c2f88b68805f1ba453a805d005e015406d88f3020229ca06dc6e900aa00bc06d810114e5036e02a802f0dd2017406d4101867e2d8c1e9892501321224240846d091e09ec07084ad0b4a166433481b281b711b453a86d314e608640a084f9091e122c240848901b61224240848f074e04042458489090211b453a86d3028213e4485848f09ee0f1459f827b081a11e425684070806169411d859909c2131c08e8119038a0e842b28b30820329c45ed8aa512ba115c61e86690062191c04c83c50b3204042dc40db96c60f4c492809904f61aec52e80c5081a101c20184e3023a11e425685a5047616640e28bb106f2159c06d8a83041904062d281b280ab00bc27c805d0dd229d402a88f3067e2074203840d16c602641e9836314e624941e98099091211b453a88f306860d143e9881d080e040427c8317186a1b6c13d803100b603843348ac30b4a184c1ea823300ea030a096c35f159d015601784f912161ba42368a75091e120429484890132015419f8343068a2d8c3e983d3124a015c1718211025a09ec539412d80b619a453980310c8e03845618599047604b42d286ab0f821b7c334890b14ea184c1198a7f02ee24ac365811d03b2283c21f8680825b1224240848f031a14d426c835f125614440968b9a80ab242c0e78055158d073e5b183d300aa1aea096c23117dd016e01384ac80af074409640558bca2b7a017c6e908da29d42ee8c65048208fc6588cbf198e334c6748c7718fe002c393805d091614a46c785d300aa20745108beb167a15842038eb5186a047408c833f143a10c4216815916c6372c1e9892517f2089c2be89f319762ae414c82a30eaa12ac02b8df31bea048460288dd027a1cf4319802f0d0e193c3618a7e80af29d42ee8c65048208fc6588cbf198e334c6748c7718fe2fe4113857d13e632ec55c8299067e382423a8ddf1cae1d843b5877114e6372c19f8e09068a11d4244848b14ea17746638ddf1962395c67881dd18a6077c58e825517662ea42eb84fb0f5629841298a6480ab122424086e908da29d436987971216123c02b8b6307a62494539827b00aa04f40a7873d0c661cdc04d80e30b3206cc2a586870ebe23ea02ac6e91cae015c704848b0ba6363c2368a750bba3194120823f196232fc6638cd319d2002c3938c7718fe2d8c4928bf9044e15f44f98cbb15720a64151875500aa372c2558ddf0a5204843b0876b1246246423a86d3091e01744c6805b0b7a08ac2eb86bd163a366c6d88a471bd638045818a2f0ee619a464d85f1039e0edc11585d7175233c21dbcbb31d6a131411b83ff15f226a45a3811d136e110445287790acd016e02b890b14ea14d40ec87c100b610dc64d405b8da61e5c3318639079a239449840558916015c5b1892507a613cc24484810dd211b453a86d30f2e242c539827b076e04f40a7873d0c661cdc04d8361081a101c20184e3023a))) (q (q (ReplayFast.packedGroup 6 0x132428a851f079e09f4050808f06da234403a84d90f162842050c3cf015629dc2958007041a021c02381a3124a17b447c408b94e602ac26784c9079e0a44627806d011502761bd83728117001c043c2bd0e9501fe043856280bf11b42a44029943e1e8450a402594ee1b8405584cf09821324268852b0a2a147c5398029088e113422c8a7b10d228845038a53004a14ac0148a7714f61164226844714e61b8426784c10992134428a851f007a017c10a8007085619343c587970a1d017e539803d14ee29ec4348a5314420cc402f878b14a20fac54c809507ae02d40708367166627b4053837b04ee0dca02fca73007a29ec510886914ee2a641eb807d13da01fc3c282ef00be05fc10680d7016e035421286cb0d1901fe539803d080e1674084817102e6192421e8058804b29e448581a516c61d3c63889230bde01fc2f785f114f629e44858a2110d229cc3708025004e02845de81110f42285404585ef0be21e8453d8a790f96242c5108869013602643cb828104d21d140b28293137e2704452880c81170d9c07188e710120dec52c8745086a02741f6407f838a285c0458a99012a01fc33380c515421ebc11088db016205e2050ca73020229ec51086e1080e0ffc0508b3d085a09f45f983d7065e2c6c117817110fe03dc038410181d20402287ca770a1e29cc074870d0a46088c3d983d315f602e2291ca7301d221a42f7843714221e843e280750fc110ae08c859c84ef06dc64b417f94ee1bcc05180850222108a064c6e10ef615e2014c17f08de14ac53980ab099e130426484d114ee145428f8a7b10d228845ad88fb0bda09dc014827714ee14ac53d886914e62d6c47d8a210156133c268864d0412148c1eb85350f8a0a02014c4070b3a2d5408c8209005229dc3708a7b144221a42ce811d080e29cc3318afd085603241eb807d03b21a0459e800310f5032653b8221129900a621b83eb18e2285c64088131532022c04a80c9016a083401480e28c9b29dc2958a7b10d223ec2678215000e10dc1f58c71165a2a72291c0950c9909de53b852b14f621a45398b5b11f617bc0bf84c10a2a147c0ac8aef04ee148c0bf846f0a5629cc13b85b502b229ec4348b5b11f62b0c4c184cf0982132428a851f07d631c43ae8a770bde17c45398a7b16b62884434803d0dc21e843e28a150cf62e1c40483d7018e030c33482208ebb101c5aa810501ae08340478afb06ce306411783788a4710dc333828114e6204c23785b501ee288401e86e1080e16745aa80d7023a0ca443f822f0b5227b430881bd0eba18e412c42778a5629ec4348a7316b6056453b8ac3144205fc01e84cf098213240d28c7104ee1f0426c8b2d17ba2cf20bfc52b14e629dc37080ab099e130426484d114f2148c0bf886914f505fe295817f108a29ea0bfc17f121629ea0bfc52b14e629dc5298aef029602ac26784c909a231c453388db000e082404a8a991542031405880b306521ebc08d817e8a472c545298a7b14422d6c0d28b630e9e281c638892300fe1f4c0e28031158609dc3e084d9165a2f7459e427794ee29ec3a785ef034a29cc52986e10cce2f7459e80e915f6299413b80c2838b29ec53b852b142e082410a8c7480ff29ec539808b012a2a641b380c507ae29c42f288e11046101c23683ff023a028403f8681065208343be87790eba038c2918a890b3227540e24a178a5629dc53d874f0bde17c40d28c71099e134409c87c1142e13641eb8b2d15322c2a59ec46d07a92c564348a7a813b190404e87bb080d2ae60d481ad0f5e0a1c55c49ed94fe1b844ab89ec9617001c10440ab815629ea4abc6e114fe18442bc8a808f771b8410587a10c3e22b22a1c78f0f3e16ba1a8c5af06a102ae055826f0a851bce53b86e10c0a2a4c119809e8157133c2a180ab0f76132453b852b000229e448588690de6255c2928a75170e17bc21b85f118e20d8404d809914ee198c3cb8b690df2184a4abc74f14f11eee295884514f1150e29588690002133c2608a7714ea1eec485884518ea31c42a18b0b188a111c5398037003a006c4858a7714ea1b8451088690cc608841978bf28f77133c00b801514f20cc43dd4543826a04c4370800112ae095c586811d0a852c3631d88ac9617133c2648c45051a113420d8425013a295a373ca75145a1b9c3d0492b925629f2582c4f914bd2bee03a806906cd01ae03b806b06cd1b5636a8c0e921332ec66a890895ef24743f2882e95bf08cc36d8676959f14041b64ac18782186e148806c80df186c03783a2957729cc53c803d14c61ff255cca570a3113965d2871b18fe320c65e84e5157629d2552c28d17a52a6e1468a5c94e30f5c50748b18c3e22c2533c0e917d9292e5fc898d149d28c66bc82468fdb29ec43587ec8f6b29f41f2860a8a73291c3b2853883cb1b4c3da41e383ca078c06e45ff813617fc06e4a2794fa1bb45334a1d8dda185202cc803013e01622a9ca7d10ea154a4dec367136b0f4c417497b907e275441940f58a8221fc022823d01ea037a364ce691cbe39b474186c88e8f39a43a3495d921a289a4a6ca7314b2169a49fca7d10d21c8206dca2101b524c62798291189e0af2495c4f507b123962a08855850a1092423c21505c510f621e8a58908b217c0d2481994ea236a40ac5ed1785119625587608643119419085b48ec7) (ReplayFast.packedGroup 6 0x31e46e9801511ee23d40568293051a26bc14384710f7220ec3fc805b031a025a056c66913c22cac3f88ad108ea39a447b8a7b1216372c72b83df18ca0264539898d17d213e47448b3f06da24bc25885db11a222dc4628539141e091c1eb8ba912be284428380e918ee2d3c4ce8ad103c100560098a7d073e0e6c33484f914f629d436986b701320e543bb8027196602b400a8b3e812f2244194401590be1da2009c669001a0e541cd801305220b0400a821513d20c2c4ce8959086e025c3ce86070dc229d204bc25f0b4a076c53a401585820afc3348bcf0e11004e3348bc50fe227844ac895b134210dc0098875123a241423185990b2e1654617844b154e1dda009c47d086e27842808669167e0a4c4d7828712de004c2d289f10af616543ff883280270264351850105be038406e806b0b3229ec106883310d2164429387f9152900361cf839b001a00541098a770cd232cc280834714ee0e6c2808097072a0a4400982ef06c1004e1cd8015073e003465983950cd22f3c14880130bda24943b68a7a8027025c5678501002627a40e0899d0b4a25644ad843703b629d2009cac5002a004c063841b00ea01dc35281e714250d1e3f889e112b2256c11b8403086e15ec2ca87ff10662ebc1498b3e85df0bbc0bd8a7a85df16cc53942df81322cda140c945179509de50e8a7c84d713ac53e4269884a2adc210417b90be05ea0fec32903fa2962131c5ed124a088a10ec9d915a226720f0c5410a31076e3048b110c0d0726146826a81e303c430041c5851609aa0d2c2851681005e2bb8a748023005c00882e309f20d820d1c3d3078a23f20c7cc830c06302a0bfcb59083505ce240848914b105c627a857e821339a458f8e710d9103de2818a450d09034e14987e506c9033e07783bf01c10326194827d10a9031e472820c8187083413983d4816b29dc370878281671c142b940ab94e600e40758648814f139462940a187ae184204ec20d0a820ed2045c91d07e100ee6ff8ae6805308240258224800f29d42368006804b04bc12681f6800f29ec06980c311d223b43c58a7714e617bc2f8808b004a149437080ab099e13042688a21121629e401e81a514ee034c53980c3121629e401e88e911da1e2c2f785f1016a022c01285250dc2133c26084c91112001c0ac82b901961e243238ac30b3200ec07480a10652033c063802901ee202447181a2807729cc01e8a2114ee1b8450885470d0607240c7803b003e01d40b9403b841a2c64293883102fe255a003c0c30f1629dc0698a730be202d405584cf09821324268800700761a4c03e87d30412046410a86510a4605c201dc0b501a6030c3c5800714ee2224539890b14f200f451088ed0116009429286e1099e130426485150a3e00ec061888914ee034c539890b14f200f4486890711da1e2c01285250982132428a851f01da02cc05081110192029c04f866b14ee1b842f885ef00521e8426784c90a2a147c3cb82810c261f843bc8c97043a110201dc649045e00ec539890b14f200f43c5864914ee19ac110403b8076149c07b827712ad00ee53b8a730dc22224510878b121629e42a38683031e0724308803d11d2149401d85a50f062a0404e868d14d202bc238820d03b62aa201dc889144229dc3708a730bda1e2c4858a790a8e184408e803d0c9223b42f785f1044a236c110855f0076199c04e81091431069633783d70b7e2a6450880070fa603a405082b900521e243238b19019e031c404847083472c64238417394d2103a0b8c413080904263d087e0800f29cc05584cf09a22a64508820901d2001a061c0b5004a149405584cf09a229ec4348a21170e13641eb8a9902e202ac267852b01a6134453b8a7b10d200942928b8707ae2a643e98a2109b229cc2f785f10982132428a851f006204241bd81730a4e04443d080c314b2120421a8423084a1904149867b0f75030e0688a73018628441178c97090206dc21a864305be098a0b9c37d01a229cc0188329013a08345088ac300820ae41318070821329dc0698a730062003c05580b5099e17b453d8869004a14945c38a2109b2022c26084c90d1a02bc07b8329065e08cc08485a518e2042a084c4cf14ee132453488690bde1b8430986670fc231c450083670d762cb404d820d0e3a1ccc00186970d2a1bf4084868682e308240038c71165904260ed883281ef29dc2f785f10a4e1e843f0828081a714ac07b8a7b0f1629dc48580d3144221a453c80250a4a29dc3708605046629cc01e85c507ae19bc54980b5099e132428a851f0de629fc04e868d015e22d207bc8fb10d229ea069c66b04f102de2cc882e816b14ac0458875123a29dc0698903016e1b8405a8783004a13043c58a7314f200f423786e101ee1e2c539846f123a21d429286e1086e1f743ca867b08e202844fd81e11422151c53d83d703921a0c486866f069a163c426882f13ce229207bc7b3068e1fdc06588b481a702dc53c846f016a14ac5398a7704ba21d401285250dc2130409a86630c0e184c11980d30f1629ec5c385a901421e8443c8a7a81a71b84331813914e629e4237847f0502028205bc52b10ea069453d40b58f2e29da053c32904fa02bc065844d0849028629382730651022e53d808b014229dc43a8c208143009424585bb01a618d41488a21011621d45398525099e)) (q (ReplayFast.packedGroup 6 0x130419440db81b629ea0b6c6630c2e1bdc30940db94ea288406d816d1321036e53a85f101b50a9e4f282a68a471f4c2914283850603441b140b3816617e223cc33f08f101061068329008212b24b7c525005d1a262ce811b0f610b7e119811d0d120b7a18ac86906290a9629287cb054919b62f684c88aa313cc2a8416182c220ba1f3c3e70cd925ae53e82370779257e5358c7892af29f419f852b09b901ae047806b1541005e4a38a750a9e1b7c00b46d190be309226fc3d9000e137a300cc7915622ed436843d5874a2bc2145c52507a904de1458b40823f04dc08f813514ee19a421b86008fb30afc15a8a7907070d7c1c189e50b1e1f624aac2b50a5611824a9c6410c7e176206dc86901b5253653e872f165e2ee248ac9cf135a26a2483c95b12b2309a482c3c514cd23666f988d91be923fe4f4848d1655218e53e88630dd123f601a820891db09cc10648e983860de2472c24f0a99237e0a5846d12f9234653d8bf50cc102f606880bd14f5233e1b4868d0136140c39646b78d6e29da463cc770c061ed245bc90919191bce099811f0de502fe216842f06520f141128a65017d22463db85ac8e630ed43cd87309113395c23a89550e0e245242ac3ab08fd21362408489150d21261e9892501b920f65ba85d6906f19a44ed89a89063295c212482380221eda3d2c66913111d4e3f289e516c90a16142842d04d11d263a48753176a366a0f8c1e903e20372144c9e50f4900461e780990512004213fc27f17060344346457d974a15f2406c4f3067e23aa28bc5170a422a1a3ffc053079203723fbc33f167d1eee194827d050e146235bc6690d6d1ed663f8c828f4308a45b14795856619b227dca7b09b2243c27d459d8c92032c2ce477785fa0baa02cc64914c60162050ca83014228423b6ca7b10be1362021c49700851da64f089a08ebb2784595474f99a633a23a5cd8f0ba63292363cc8919161b1c3668a888e8f29ec3c5886911fd1d164d989a889ab135453e471d823a1ec20d6c049035a069a1b2c36514f91c2623e846f134905860b088368dfb29d437085668de7167c36446cb8ce2237a1dcc3b914f91b264ec899c8d2f19a44ed899c8d2b19c45d143a98dba254c1d44439817a109200bca750ef6005a21acb0315ce0e643a3427d84fa10d421c8a588c9729cc119803d0c951a4e09384228d0f17745d4466b9b2e127663c849d1b4919363268a768ca30ad4529464d8cd21ada321c38f0f16240a311c481085209a230ec51d0419185624585ba8c230824171860f84de2fda304c4f309bd181608e861d178d18063cb8ae48bff08a463a44d589e613522fec159057225aa0c3c735030e1cb22f4c87f08090ffe4a883fe8bbf171c46788c68b4725444d3459d94c617f43f7457f84161f745d3457b8db61b842d645798c721e5c43d83b4877325141dc4577923a159642f816a8ac711bc15689c68abf0f4452c454993c214e21dcca1f077114e62a78c00813b12344a5851d013a0ca4022c045044914d61638aee8a6720744fe84dc8a6311bc19884628a472e04104450f94f211bc01e80ca857729e448582ba8a0b0a4c5c544fb8cde0f5c32544eb89ea2b12272c34714110d9652083651626185224ecc79093a21246d144d18b4a076a267c641025e1cb2264c9250ed9130608d81a902f9128e53e8a0d16111246148870888c7052c4be430b85220c2a22ccb330a4a0ba2132c265191208fc1208c65157a322a1a8c35114f507963cc81e488a704c458640fd81fa29ea110c22114ed11364328530814f28f4053412d827a04b2225c56514f9111e3438a7486430ab4190443d90be1da21d1c3a314e510ae15684908843168c53e4413966a29ea207c53314f90c1e4f183068807177c53b43ff90c22e321f8c86318410ee653e86231652182a0edc1db14ed071615481c4876b2ad439a437b8b4a17fa1b9c45314ed0b0e16185e886cf04cc3a243658c1e29f21aec01d003229821a3c023003e2982185c50106c50bbe6bd88011af10b7e01e87b0856f19cc2cf867104522b6a12fc2291879091e29280bc83db276460041e18a0214720e0c50309f22ee2081cc97015b040c53d40978432149c107881d0319016e53980e900fa284200acb4914ed003653b800d056a29e416382c5073e0e6c22a845f0892278433487b917ba016c2f885ef11ee08dc4d48015001a0ad453c8a770cd20afc4f082c7073e0e6c16287b900b617c42f78237135226dc5a385ed013223d447b8395094a10dc2258b0d0a0a2de41ae847114ea166441e80dd0b4a184c3bc870118ad005653a86e1002a085402b8709086e1ed4149881d0946152200ac00d058e0e7c1cd82c50f72026447b8395002a20242278a7a802b003453985ed11ea23dc47782c7073e0e6c16287b9056a29e415f8395105e11c42cc87f9095a0404545801517122cc202dca770cd209e453a40158a8207b41f68013850e049c194400d8736003453c8a770fe20adc1cf82b10cd21ee44ac895b0f2e29dc21b86ed0c0d003653b800d072a0e341cf839b0cd2004c53e8eb509ae13e440e8cf114ea32c434286d3174a1c8c0e883b90d6e29cc5f4871b058235e45fc898d047e363c1388cbf07be174c4f0818f0e4e31944d08cbb121211a4519858b191a1d5427d8a3b18a629ec6e58d9b1726360c48584ab1b2e) (ReplayFast.packedGroup 6 0xb8c16f8a9884271a7c3154123939217d2050ca73053a29e42cb86d314f600f45168599074a1db432e84f3067e0f1409180a110be1e443ae40a18806055447b88ef0a9e084c2cf82b70f8a0a4c53484d918d20ddc050421391de23dc53983a51656267c413847d12e610dc4e4821513fe2a6416f83d70315048e15882130b9a090c19989ff0136048c47345c9919e2a1463243cd8b920f32044c0890f5d069e246814b034d02862798a73078a197403582b113fe0ccc09587f302460474106832901411db624688b88a73242c3b6440f998e175c46d8c64853b29ec207890b13661a745b18825103e20a414e8153193625cc2f78b430a7128762f78a1c95e3028410648658b7a21945074ae5886e10f2207cbdd081d22e60a588b892ab12342358954849708a41254a558452308a251c671094505be0b78a548c0318046e94a3398fe28ca31bca4d0c6d2b6e0d88c6695b31b743388612906b0afc2958834959f31e44fe4acb9366153c4cf4abf996224224f7c4ef07961d8a430cb0713dd1ba66c186e88fc721843f14abd90d230ca26ec4f309b91ba64e386e890e321c43904ab793b22b3238eca7d09e61372230c33108c10fbe217812709ea107a072c08d01d203921b4c4f3084902be05780d106d108d653a8a2d046a0fbc38e8680956b19a42a44a4788fa2682272c5d7175235ec53c8c1f09ca0a6a4e0c9e90916270250ac869142928f66f98df5126e238c5234a0d947a29da4f7c73913de2832558c8db14e92ab660f88e3171d2aa627784e7150d2a9e1498470953b0f146174a9589160a12541c3d3078a2d8a52fc5db1bbe379a2e1ca770bda170a518c46d098109ae2468968813b18341358503013928a64ec8af694270f4c48e8099018923a66448c8b0f5623a453049c18cd226724d7cd83135d26662cc8a3086d30d8c56e8368852f082c2cf8b4482270f1414b400f801e1edc08949979b0a1622304c2e30c11263e43688690d0924b629588f8918f12345bb48b988de255230dc4f30c351f565ca8ad88f3b0e2431187588e5f16144638c64896f162425b8a0d0bcd1c2e63b8a128dd31ce45068623976a365a28dc3c90b650d060498053065212ca015c09900550cf653c846b05790c7653c831d13810bb653c89f505d90af653c831d04e60bb2125c7d50415024614888b90122150412583cf0b6629ca125ca770bda19a42e18a7481231e7415e84fd067a01dc1e0800d0122122c148870b0922188c07980e306f2013428d824b074229ca19ec2bd01220f04148850106da0cf4006839d09160d0433142bd94f61cbc42f8a77125a0af44c788bf0dd229d24c7c72f14f6217c4968a77057a263c2f785f10e5629d24c7c85f11f124b653b8921131d0af65398a7b0e5e217c048848b09220a441e780e913320b8c567892d00ea29d457082bd0af231ec53c852501591cbe53b85010522122c248809114f61e741e7830b00ee265c53e807514be2b4c508890f14ea241c3974999879e0134256499794520134256479d94ee19a43ce85ed03b629d24c7c5ed11f11cce4cc8997131e129a34ec86915a613521d8c7330d3a0ec24f9c2370fe1011607580448c0f1b6c2d286068b0b161464189f3157e15f2538ca770cd2170a083c7af020e08322f3cdcb14f639a42f34a6b8a4e030a52aca750bba2e424e6ca7f13990bfe23d82fe948f177462e471d84661c7216fca7507ae08d453d82df145a1a02520c6d3150928f606d8b9685bb0b7401c87ee947729846304a338362320a4e1c1b118c122e6245826886eb270c45c436f8f5e329c3d7836f06ea2ce2518c0530d4d23362798291189d077646686bf03b928a61718b9891cb0f44472422b845621ea513c7cb1216195250ec91d10ee23e23a6c91d11311cb63cb872c880b12343a64401880a2b2c20046ed94ee036c37686069433333c14c4a1790d205aa113c227190627cc55f880e9427273c63f89f3118e319440748b7919e319c3018c648e471c8c45b49e780162544393874f13cd215642a8a728143028453a42759656117413a89a882db05b453b4271939e09c2506cdb3148d27f66d98a548eb336cc3ac49fb9b6229523a4cb1d0e91271e58e8d9c937f28ec3a449af94763672132c265197d269e1328cc0847f08fc65f4951847e3302005c23f0015162e519858a8baf28cc2eb48cf946632f22c2cba50b091c6e5d2871a844f089c2c24891955a233a308c89114f915e6157861088a71b742bc41398272114a3f1c9510fc513c61e884f08c1f21a461943d585560f52154c2a90c1d1d1e1d287468d5328a435441ed927a07b2096c13b02590a061408a7c8d6b26bc53e4145828a1ad24bec97d14ed0c861908a7889ef242c11484f684732fa40c786d30cd217020c7ccf1174a1c6c11f8bf9134e26340c789bf04721b4c64689c714662a1463242018a5608024f6c3c5195d22de39388b693cf323411c48b7916e08e24f1c3c312b210da4eac6690eb9273e113871a938f330465e85d48e9f331c2ee874e938309cc2da49bf8016330439349af929e289a4d3cbf9131a09c20dacc6b036a06dc64c441d961e107432249a584660dca0c1c18307d91ad609586b486ff141c1bf4991946229e24c4cd8f1b2e257a4bec77b18211bde73988888cc711b43e984608a9b1f8c21b44f184a213c4290854c8c2f))))) (q (q (q (ReplayFast.packedGroup 6 0xa8a0a9c3231015010e34b8ad1080500b60a989d505ce29f40118a73008638243818c6504822fe411389510e9e33c464689e7131a2fa414f8adb0d821d240168d791b06271c1c48a790bba3ad47448e5708ea372c25b8ba91962103a021c4f3067e05fa016c8cd09e60a4424b8043079e014c157802d06360b8c31a888e8047236c011419d9af629e46c78a3c828719a44f08b2a821f088c2f887a081ff19a423b40b1833a19c42e04023816229e40fe89d901fe29ec55b80230bda249461e825f10d60844339859304a5008e53c89d914e60b9c53e833f004613e44f68479049a02645bc83c50b32012c07080cf106603b442181a914fa2b1c27c87f7078a0cfc21781431536105c087861111ae145a0fec2e714fa008c07f8a7303fa17b453841fd874e13e423c824d01320f140a181fd01c103fe6e58d8f016229e42e98cf11af23194120800b14f6098c5fc822712a21c9c2348755095629cc4c68be9119e17546468ba10e720a7c0a980fe85a7235463a40ff9c1229e42e98d7905ce06c46c78eb508ea03fc63c8d971b0632c40b740ff94f23a242f38e570fda278407f42b785622d8a058c15301610ac61e988490096288a058c2e714fa008c097847b025213e4126809905620cfc169803503a61a94369844b03ee0f5c40e87430d021a0c08e823307461ec40588a7285630ac41318a7a85631e5c36982e714fa008c27c851d025211ec12682b114e619a401e80990c26011411987b102360ca4536820d09660f4c3488599052626120cac93703290ac65698a5306860d1453983330c2e00a201fc39314f224dc6018c0518be1ebc2608841100611f401f42a38d7e1b120cec4f70ce617020cdc2b1058106563d78194833306d40cacdf31bea23742608a8114fe301400184468047008c0a9c669043a100a011c8db004502fe5168a7d09ba0fcc1fd82350f62054c2d840238cd20b9c15186d30b8229f4279851d14e624143cb86130466008c0ce8199032a02fc21141978ad211ec53983a50da6241415b820d0982252c199819b032d084e6c78b0704250da653c89b30ce619c411485ff0f4205244a3881b0fd10a8e15186690da61e5c30942a398ca090453d826317f2089c4a8874f198e17740058729053e2b6c6678299054619a41738eb50ef21df46328a7b04c62fe41138adb199e372c23a81b11b1e32c463082670e922c1c10984ab06d20ee45d48cf086d3377c6f587671b9629ec7048e890bce374c3c38e571bce10d45958dfd13ba27442e842c1807a11ec1378c1a81a7034c4de4023804624d20fec501025e215c0f0832903fa12544a540e790d22884370871f077a2ee41e1824312b21c942cf80e6857704a4171417f852231a402983c1092e010c2788369058205fc2748a5706360114195832d047a145c1d0414d8dc205342e0425194e60f141d282bb01d22bec508410390d21b841c98045046608bc2d282510cf2184c2f88102877336146cb895e856f29cc02280eb056d0aee15d8287085a14621dbc34f17e10b9e17389ea86eb1de42f142e792b6256421b840285bf29cc53c83a5007a0034344414d829a1b845108869122614742f68a730f321ecc16f84c914f10b7e53983a5007a11ec02c42d38ad223f20a7c47b08021eb42a04023898211f424c894a8043008c01087d4827704ec09e8be6828f051c0a78be68033006400d87d4832f0f1404a868b0226065c4a542bb8f5e29cc1d2803d08f62a04260861715e1040e3708a21122617bc5a1896b117a1f041d3833f052629a428c842902050ade2d2847e81031b843bd865f0b3213cc28e808117a2256c4ac84370d421f6a14ec375086202a2116c60d0a062aca109c739069e1ba20c1c01714fa1a7c34c859505ce0f94140415794fa1b841dc4149944e29e2050c63706f608b2040c65f12960ca411285a50c25019e48886a8802f29ec0338017014229cc0a485990db6276423d803d0f922bac516893d0eda1bcc36483b7079a05342de82430b9a273404d81a91019019e00b86cb13b224f405086db14e616641318aeb02ae05243e4847b007a10dc11183d3104a24644918183056e0edc3038adf02961964040853100ce03720c1c5bd048608d438b87130e76127a0a9c2330c49005e53d8017029329e44d982bb02a61f2c48586551042207c0a48949128e10dc52a414994f21a643a240e7886e076a016c1490059005e00b876d01cd005e131801682af1df44d8895c802f005c3b680e6802f005c073846f08c5039e34c875c802f028436d81570e66039c00b87cc81cf02840ab85990296112422a86db01ce217c50e87910305039e0ab84490d32166405086db0442052c539816309e600f432c809f010214c4171806700c632b447385a7075a0f443dd401781ce005a0aaca2d1b46055416889c8830729cc01e8c3b09e6147430b82250b4a0944309847f10aa29fc1d6887f0305048e4ca81230ef21e3430941578fe225244a38437044620a434c8b2a82ab282400f8da3171e0b4c2df873f046902862c780a08247178422740a1814229ec36587c9086e100a050c11f053a29e453d8a730da60284279815514e61b4c01e8a2d02ae19c42cf854f04521efc4b988250446240c3af878b0245055647f840302aa153c3ae846f0d3a058c39989a90426082c3df897310f60a4c20d812b0a62) (q (ReplayFast.packedGroup 6 0x2c0c6ef82390e921e740998deb0ece0e640308d7b02961454237851f146229ec0cc8475007a13cc75a8dcb1ba6379c6fe8ae7163e1dcc0548e57145a02c43dd810905961bc460f8a090cd21fac11085a8807f158c2318d8f14f6372c14f8b07042612ac6308deb17521d9c6c28989020e374c5818de70732023c369802314f629cc0a58a3108ea382416a880b180a37f4573803f0fda01aa01fc6d31cae10547348669007d023e6bd83c1017e005c0aa8c1f11161bc45738b1f0ee6023c1718bcd0462066416581090656100a047c023091a29f427983c1029611bc53d87330ac622e401e8c3b1c123ad438e84e307f606640be82cb035e0dbc0848379011e034a05fc023091a29f427983c108de118c0b18475029600f461d8e57145e1dcc05f82e3028a2f3408c84c3186a08c40a785e905ae0b3c1b880d4817f395c6e58a7b0046052c53e85631b1e00f42378c3b091a22e47048eb51bbe1c745eb84e30672066460f8dfd017d03561df83e0817f1bc457382cb1cba1bda035c66900d502c6195840281532c7c3b986d31d6a105472e8e691ce63a046038e7f0e0e0b2c3788c1f1b46369419b884b0cd20a8a030ca730046052c53e8515001611bc28f8a7b0332377c6788cb118ca2fe41138cbb0d82090411f874f191a009c6c78b0704721d242e983890ec2123445c898d08ea1b4c2ee8e091d6a2fa42078ba91b0a26240838b03073201840058a7300461b4c0a58a7b0cd200fa030ce6900c22b9c20a8e570fda19a4035c53b0a9101866ef8dfd1bce372c6e9403f8806047c29d822115a219643e7811d052d009e539802314f6058c06a86d300c2100a005c1fd001601ac53c802314e617cc53e84f3091a239404c824d025e052c4a1805714f600340d5871d17ae108427182b1019e2ce41f181a70b6e172c2cc87e6801729e43698a7b016201ac53d8a791216008c4a1846d0da629cc00589b3145a1f2c41c82450dae15ac11a85bf0ada272429f80bf071a043c569881b12e631d2005c06b0046377c6788d7918ca09040058cc70bba1ca423480a91b1e29e42e987551b9612ac5fc822712a21d3c6468ba10e7237ac3b38a73131a29ec4a1847514fa13cc75a8e57196232ec3608d830e96041c6e982a11bce03d40138ad10805009e035802313b229ec4a18a7d14f21b4c3e7803f067e0d0c1a28ad315c62d8c50382d316860f4c49182150c7a26a448a8375041226dc2898027114a28dc3a0837b0e6900fe53c806b14f602a43e78ddf19e235e463282410016331c2ee872908d2363c2e987551b9612ac5fc822712a21d3c6468ba10e7237ac3b38e57004629cc0a58cb119761b046c1874b020e0a8453e890b131a28c423a86d309e63ad438e881d09c600fc53d8b430ce619c42cf81a30bfe08a42de8243141e026c2888112807f2fa42eb8ba91322222c37882cd145e1dcc01f814b08da13cc24689ef120a0dbc0be811d0f2e18fc08f870d115900fe7048ae71cba39cc44482cb044200fa07ace6901ea0cfc04a40f599e238245818be9082a175c5738ba913222c8a04ac51d029628c423683950226299c04a8ab904bd02a6539806b004629f41488a7909e612340a5846d128620d453d890b02620f3c498812b0232109c0be842d14ce1eba035ca7b14f201ac011814b14fa015c5398a310a5613cc1d0824d013203ec2f785f1035629b407a83d3145a1e8430f8a790f9626cc0f6854f12ca10c405440f58046052c5398a3100d629f453c80f507420934295809901f601146028ddf0ba6363c6788d7918ca09040058bf9044e254439384690eaa26345f488cf0baa32345d083890ec2382472b876b053e17c42f7846d08ea145428f84f303623ad453682e707a6360c3d0874b0dba041c5818dcb1ba6379c6fe8ae7082a39a4568855b070604e410b811d06de05f20d5c34515a60ada07dc90b09e62b8c0d18a6c81eb07f42f9406b804629f4539806b01aa116c577406b804629f453d852b01f617c42f7806b14f2153c4d98369094d01ae6bc8cf114e6008c53e8a7b14f203d41d0898d18ca2fe4113852b01f62fa446786c11b06363c12089510e9e32345d0874b020e377c6e5800b198e177439484690ba61d5425587391bd61d9c7048b0307320a7c0a5846d08ea1b4c28a851f09e606c475a8e5700d617c42f78a791bbe04746588c61175226444458ae7082a39a456887cf052d01ae0be81af03560dbc035831b877e2ec42f440fb94f2008c53e8a7b0a56242c47d886b10ce103207aca7d14f6008c29580f514f2242c09840f594f229ec53980230586242c36983cd00c20356266814505c5018614883cf00a6008c246845b063629cc533814b146211b446685150a3e13cc50d83611782221c07d80d501362dbc0be80f5126a169408c85bb16ae08cc267806115a22b644bb85250c410f36011852b11f621ac433840c87830f443b143a18a56098a098c6d30b8204c434a41ed94f20da40f6432b8d961f2421b431187a6226a173ccb102dd0a8e3cb8971109e30e43094199807a066212fc17d02321e8a129c677140619cc251402391b6008a0fec6690b85041e6ef81fc8047008c2f68a70805b0cac0834023804617cc01641fd8f0e04cc6f541a99bbe1d9c6f58dcb0dd104ce4fd862313f900b601686d30d6d04c609881330ce60c420bfc55711b2) (ReplayFast.packedGroup 6 0x4e675a8718826b3ad438a40b18ac202c2069ca4301a504c62848296824b2b6453b412391920772089c6d306e9042e4328a7a821314844f7410789ba29f2081c46d148d03ee0c78a7681eb04d409c40e783fa29da06ac4ff11c903265208a76817f02e42c540bb90c2084a05cc585119d02c624780e507a602da054c77d136e059a050ca4d0141025653c81290582082203ec2711905019e13e849701920494493406189561d92007c00f13a9005e6328584801f018400780030a56055a007c00302ae250c0308003057e003c00b87e5123a2764417400f80c20b140338535091a04bc27a85b7156601f453d8061012a02a44d980670da61dec313800f0b022dc42f5407d85e601f204ac09500c102a6030809514f1003e24684f5025e204416382c501520d2c136800e8153189c51684f506ae1b9c14e409580061db40ab4067800629ec033808194fa2914431406780c229ec152876d14f226cc53c8a2d0da6000c42f890b0b9a019c21e8539029205942f8883f0ad61cc4317808080c3018404a89b30cd21da204ac0610f4a000c04a85ed0d8621cc43b840a812b02a404a812f00a6093405881a5080a027420140b1812a09340548053025e12340018a7d0dc2287c43a822d080a02341e780dc812b025403040a98006018405485f10bde02242a4408b8d3e022a054c003143a022413c409d8bda158204ac9b30da6019c0018a7b0fda28b43e5885f0aca1e145cf8c9b122e247c44f88a1114617c44b983b10a9e167c45888a5135207bc4b24081955e1f0c105406193aa29e403082ad029611bc36987970cd201ac309406180c2000c50e891d0102116c4cd859f0ce219cc2bf88730c86149440940898cce1a6434d808a81031b4c0308a79029611bc22d806b0f2e184a035c003046629ec42f8c250f161dec55d406180061b4c50e8183123a199429d81931309009e2f88aaf0a99008e66385dd1431002e4f088ca800729ec011800300d6002c539808900c204bc24685011566252c19488690b362d4414980270e66226c04089b48113002c4ba806a80fb052c09787b712c6148c04483e280d7008c236800b0dc229cc03585ed124a025453c874714f621a43288943000e02a4129406b80d629e453d807d0016000c011800701cd01f6011814b14e611b401e8c3b02c6018400185010a3a185c126812f10ae12344a58aa511ca01f415d87b712c604a45d883bf021502563368a7a80d70184001850100461474539848d12960264089814b08da185c0058a7b0622285a030c09514f6008c236800b0dc229cc0308a7900d6098c3b683a5056a253c5848871016101ae030800b004629cc0a58a3100060274280824d013221a4089872101b604a403540b190de167c0548372813b1404143842d118d01860118a73029628c4005809d00c102a6011814b04662aea04ec5ed0991025600580db12f901ae53c816305c6052c51888f907a629b2030c00314e6002c370894d10d2242c0e080db08f223ea001c8db000500a628184f31771009e58489e312f9000e005806b000600a4030802714f601f60118a7308de052c00586e110d22ee41de850311be0ad41e18959120e147430b84370f16151c129402794f6008c001800b0dc2123445c8869140e1ccc0138945024619a44d44027804629cc00580610006052c01484f3091a22e4237846300fa35ec67881b118ca2fe411386e1053e319c360824112a21d3c64682390e9210ac6c78b071b061e740d48e09007a39a42ee8cc71bbe395c23a8a310a3a1dac3b88cb118c22ea43358107160628bc7388e811b96374c6f3802715ce397435e858309960a542fc85730e0a02543788195059502566bd8d8f183e19a41108da31b4a0b4416780ba80fb11bc16c82d5142e202c1e98a670c3a2f742944003801601ac53d802300fa052c2368a73146229e4030800b0dc22884434890b142e244c48383d314ce147450a820d0f5e24d451f8003006e2a041198a070d72111c2b387c70d5901f603e8a7a811f0834143883080fb002c03e8061029901f60118a7300161b84030802914420f14533807d128613cc19f809480fb21a404e4029801600a4035c6e10f3219a4359402994f6002c030808f015229cc011814b08de1b840038bb90a0621a428e8617077a288401e845b00d624e41e18959120e10dc3c5841109a202e459d8bc90ffa01f401440a980161b8401180071772140c510814b073a094204ec14b1462244c49c809d0c3a16945a58392811f29ec53c806b8046002c3708869000e2ee4281890b077a01840a58a73120e24140818a310c39018653d8abd001500fe37d89f6804f377c4458dfd126e300c51d819c8017236c0118a7314fa002c0b1802708de01840118a730016009c369803e80c3118c15982bb0c2100fe53e85150a3e058c237814b057600fc15981c8807f29f415d80570132093409784f30f6e082449581f715c201fc40e874307ae0dbc318402794fa002c0138023091a22e41318a7a804f33c46328241001629cc658823f0e9e323423a86d30bba331c0118a7d091a22e4704846f007a08e4279814b03623ad46ef8bf902c6089c65d86c10e9200fc678800b14e632c46328bf9044e32ec36085dd0362331c0118a7d091a22e4369829f18c22ea46c28241047e1d3c64680271b1e2c1c4c481071c12))) (q (q (ReplayFast.packedGroup 6 0x37e22c866e817f2a341a4407d80fa00a200dc9290035029e0bf85d10f261aba022cbf906ba011202ac71b0b0a254405c85d5191a1ba439c8055014d02c605c8cce814329ec2d780a0803f05bc3018c1518ca007a052c5c70e7e2b22050ca2b0cc102563e482a681171664419408984161bac31c83b48033379c00c8c588103372c0c1407394160db2035c5090bf501a63cf878f0ba1019e2d2899880cb16641d940638a5e05fc124405b8cd226b44e989a0809324dc02440558042051c54640538772374a025c62d04b101266018a60808b03e41bf4043918a139201acd8f076e0a6a016cae9007624dc37786f080531c6c397402594fa21f4219402394fa21d44a78364803f02fc5c8400f90be03f2005ce890e1d00161158896800729ec0018081000a003c53d85ed04c6002c001400f8046007c126800f000a000c53d885f0fca27642bb8c25016229e4487847b1032052c01e84c1155609842ac880b11da2eea011c005003e000c00781ed106a28a42cc89ec803f001453d8023103211b40a584c10006217c2bb8c2514f2243c01e801f0046000c53d800f10be30944868a4d123a1f9400d89d90da609840b0822b0ae9008e0078003149a29ec36981ed000a217c2368835145224743f285990bbe14ac231839501421f62007c005006a11b40a584c114f6000c007848d130216dc2168329005a0f1a007c043000a00d4236814b098229ec001885f0aee309453c890f007a008c0078043000629ec01a800504b615dc4c08a79007a17342f886b110be3094487814b08da1b4c10a8671004a08cc03585470c9629fc45a845b066206bc139806300ca09ec2778684804b1e5c3094023803e363c734800f08ea010c7048e57000629ec2ed8be9006a096c07d85771af62fe44e78c65044e25443a7898d0172008c4df829f0332360c4e3879d19e217740d88cc714f232c46308ba90b12257c09987650ed61dc42e685f10d62217c612890f0da631240008024803f007c0524025800a058c007846d029613040018a7b0bb6395c014802508da052c08c812b0f5a14dc022826a804b082402d87d5004901161ad8a66808729ec00185cd130200142468835117229e400585f1011500d63bd86d30ca500b61ad889a804b11d47348cf11b962ea46e98c1f021a1bd45818ae9175a397474086bd0272160c0ce401b8f360cd2005c14b087a255453c400594f6002c13186d30cd2006c0028a7b0006002c0bd8a7908f6269416f401b902a002a002ca7b0006002c0bd8a79074a24842f686d3102a1e642e781e50f6611ec01e8bc907462aec02c80f1073e0e6c4ff80050b1a32b443d80f71591002e00d8a67079e002a00fc0e910be15dc6128a79121e11ec01e8a1100d22a8418487768017006c0748c15003e26345fc800314f6217c0078be900fa372c021800314f6006c0748217005a02342598aa10b32012c1ca8391072e0e1c02d8a1107ae01cc4798501004a2604005809501ca0d7c21e800100aa10da016c00314f6247400d80e9003e1b4c01a8a290fca276455b82610b32058400e8225005a29e42d28637067500d60078a7b000626041d3801b01d200d400d804914cd00d653c819b074a11ec1d1803500b62844117820900d20464095814515420eec1e585e9176212e442b404384b615dc6128a1d0be229e4487872b047200f42a3805b14220f5c0348cb119e2069c65d8c8d031e12ac0218129096616640258209001600041378c490dbe2eec33f833a808733c465885771af6096c2f88a1d10be30947048be9123a3a242ed8e57081e1b0436986b11752084c6c189890eca374c3b5810d1606010c3f289d9156e2b440b08c490afe1ef444688ba8087395c73484750329006e0018a7b1302006c021402d800629ec00e8a79007a11ec42f8a4d123a1f942ef85cd0da60e943f78645072a149405087e30fae167c21b837b03b500761ff8ae48037006c126812f09ea007424b813709d606940638341066606b200ec00300362474022401b811229e43698a7b000621141d38153092e0424029823d00ce006c00e803710160cb401682f903b9019e0e0815280a7125c08483c900a60e9c3ff80df013603ac07680ef00ce140c2738aa915922ce42398743064e10fa0a9c00314f6022453c85cd087a17c4045c003123a1b4c3d4879713c222642e3873f16d2022c1da40898112054c0e0408997f2273c46d8c65044e25443a7800f196232ec0118239198e333c2ee898d000629ec5f485d704ce1d242e68e691d12176c6c78b0703c2236c0018a7b0b9a1b4c014851d0112065a0f0ce090aee096c6bd85f11b061ac46cb879d03c2127467841e188ea395c4fe87650ed61dc40a481a1026a1c3c7408bad160604346e58dd2816f11ec535404994f6000c48e83c50ac9011612681e1008a08341f7894b05260d6c4f480b7195d00b61068049005907b653e86e10aa5077655489408383125c2dd83cf14ce15020d5ca1d0353097411b40e5849a1edc02580e4834f273c4a885d50da617220d1c1b10f69067609a81a08333331c66785dd04ce32c44e1413b9bce04ec62c407d836201f20cac1651899064e23a816482af39740ab418f9b1e1d541a789be830714f46ff84a882cf37f41644165945e1dca0abca2f1ce505566f68e02829f37ac3b3414d9bd6380a0a4ceb50e21) (ReplayFast.packedGroup 6 0x31415a8e090ed61dc40b980b518ca377c53c82b305721edc26f84e312ce0ad47048d7b14ee000c63b8a4b19e232c45fc898d003e24ec23a846f007a39a46e5845f08aa015c230829d01aa01ec03f87d507ae316417f8de7036a05545938ae9175a246c73f819702a6068405982cb0de2307c1bf804501e20efc04740b594ee1e5c05a417394ee29ec3708a79018a21a415a8a07123a0fac12e8a1d121a19a411b8015089e129c1fa81f9118611c2062ca770cd20aec53c81fd14ee000c53d88690dc2193404c866908de278401e8a210a0217bc2f880c514ee21a437082010cd20054510877b016a1e7c1218a070832113c44a868f03fe1bf2062c237089e05cc4878a510d76202414f86130c5208cc062829d08ae027a062c0c514ee000c473832f0b32037c0ec81b30a5905ce53b86e114f2001c33485010a1e05cc53b81c90cd211bc01e86e103a61f4c11088b482e7137c4b384e30416184c23f8a8f01d205ca15dc20b03b50a7e3cb8a7682e705cc009420b8f2e29da0feca770dc229ec4348a790cd20a04237803d1442247415d891d000e29e42378a7713c229ec434803d0bde17c416288130a1e0bac0fe85250652310c428829f0a4e0d3410784c704150aee163841105d617141eb80df10a20aec1a642c5921e0e941f541fd94ee17c42f7891d14f211bc01e88691442204c1758a110a4a21441eb829f03f90a0653d8a7710d20b1414042c7921e0e9447d42c594f229dc3708a7b10d2288433489e1128a261c00a89a90402281c2f042c18f8a1f8433d80f909f60ddc14980a30651069e0d38b2684d31e5c53b424394ee090c54940778f2e29da03ac9cb0d4601d403b8a10817b14041438363017a09a215dc2190b3901964ed821100ca260a037ca7900de0ade53c83a5007a0aac5df418194f6242c510818112fe275c10742b1890610a41f642a994f20bf423d82ea854f14bc3628c40814f278429780a7124604fa152c219036624042cc809b11cd0a8e2cb8b7c814f029c57f80a702fe18cc355858f0a5d0a7e37182370fba19ea14ec42f0d25060653d8a210db21cfc2f2818112fe2b2214bc5990b2e23aa0d3c1a71be909ce23d8869007a1b840558a630c92150407780ed084a124c24180b717620f0c5848959194610dc17a880504e604ec194429584e60a1c21c41a990f217340d4428994c617da13ec3cf0b7615442a0864100cd049e27a8ac505ba0922051c127153e107c05181748277046c2178c9302e9006609d813d0031033e04c80ce800b001443d42718a9618fc4cc41c1923605840cb81c084db1bec06f426b8be217bc2aa426785ca09cc45a426393c2216c57f8168841716fc105425f8a4e14a4292854484ab39a423a825084a705940ee40f994f616a4324878b01f1045e70487550176045a0b2c13d02c9045e09b889d022d09467048061021a045a01cc0eb0071077672b8475029b377c6e58e09017624ec09b8019022f1dac0ee40199bbe372c53d889d029a006462f403980720c8c08b418f8566063a007c00f14f5004e2a08969002609a2126c0630a5e292442942318a1a1f0463e80ac81ef20b407b41f78cae26ec42e824d134105966e586e9027604dc0b2419b8a5e2db4118858f14b61e9c353413b9b961ba449d8dcb14f622740a6813b0a5d00ee63b883d175206c46f381551606066c574803b126e300c0fb86f082c7395c293891b0242058a03ec37f00fa307c0a38756849b27a4124cac5018d058e1658162848b24740ef84d313b609542848873094a168a11ec02918ee293c11e416f97d208fa0b1ce7f02c602cc0b781a0848717bc2f88236847f2fe43858c77149608f605889c518a108d64c6883c812b095c04a406d8f020b6c3e38c7d00da2b4c05640678202019c532423196da296c053422d8d0e06c2115c10d14be0552113c87f04d1082e53d84f9062e19ba0fec34d01bd067609a819d02c507b644e814d126e300c6f38a6103d9050663b8c65028107de530829a83df23145048c050d9d00b66e580531bce00b2024ccb1009229d20f6cc590a162e120a0cae9007637cc6fa89370de2238c16d807c80932ba402481408307060c4d3417b82f6269a0f2c669051100b66e5802c83c3247c1834081809202020efc91d0ea507763b88b03175a052400581c1826a06820d8c9970c0106be1a182a8835b04c45b98144834f363c6e58a7b164e2bd46f98937155a1bc20cec4751cfd05066ef803b0de2177403e402d833a0504016419b82ae064c0a4819b0341069662a80539b1e014a0d1c9230889037606e83610b320a4c4c2419d9b9629ec57481df005b363c016419b826a11d4005419989220b8a0cbce7f02c505963b58b0302c9065665587750292068409a8475001505965d6816502c2002c0ce418f868607220c1c71b034600a20bdc70b139e28ca09cce83027105be74184ca82c73a0c2c141619d0204e20a9ce810995002e740800a829f3974383414b9b0a271a0a4ce89029105163ac814e826f12ac0a7413387121d92098c7590ec902e605c85d480fb1b9401a401f80fa007a06fca0f01bd009e5688026825f1bac0984113822629da095c19b14f101f603e88b682533234391818e8213277c0e740fd8fa6158a07cca7b145a2ff207bc82b0d4d034606883da81e3322464587ab0ab903964d589d31351)) (q (ReplayFast.packedGroup 6 0x29dc0118a7b001a29e4100802709f200cc342845d0cd22b4402c86dd01ea0884302405994ee000c53d800d02222b4401184f901ce29e4100802700661a1422e845b11b600f423580990cd210dc3ef867b0a4a204c2da80c10c86294445588e70b4a16643fa4033880629ec019886714ee000c0738023001a29e4100802711b619a436d803d09f211ac04c89db15a223c421b863b01ea04743cb822103d21abc32c8175019e03740de81c308ba0f44250403394f229dc33488db14f6080401e84f908d6023c22e8059011e12fc28a851f08ba29ec0068a7908d6008c27c8a7701ce080401e802703a2074c198808b0cd21b6c4ed8ad101be29e40e881d3066213e404c80010fbe19ec3db8525158600cc40985b5080e2d542cc8a5101ae0414536820d01a608ec1bc40df886e03d4110860480b3088c1638adf14260162047ca7903a2074c19888db14f600340118a770402009c01e846b0cd2135c06f8a7b001a29dc53c81d103a60cc446d85ef15a2023c0e881d3066229dc00181c90f6e1f4c3cb806481bf27e456f826f07ee1f4c32c408f80021f7c33d896f0cc5022e53b89db0cd224f408889f915be0fe41fe8274804f13e453b80e70132276c33486e110d2253c506844f01b6005450388f9094e1df424d81db07a607e42d28361185e0a4c0454023801a008c27c800d0046053c28a851f08ba29dc0958a7914f601ec23582ad063a0fc4047800d0046053c28a851f14ee04ac1618a7914f601ec23583f101be0f642708026811f05141ec84e1007a0ab442f8c25121e1e2404788b4829f29dc53d800d00460fc40a284f90d09051653c812b001a008c16181d103a615e206fc77b0752037a09ccde715d2055c0c986f10596053c09c819d0341009e53b83a914f20ab4073825b004e149419085b50132296417e830301c504ae0068a7b14ee0fc453c8a290b3217f409582b308b61ee2095c00d1452166453c8a7714f6217c48e85fd007a09840ef802308d607841f8866902561ee4295892d184a281c4878b5b0f12149442787e3004e1b7c2ad801514560312095c85f14f209bc0958c4681bf2f5461887b6806700cc0ac864681ab1e5c53b4093826a068203bca770da601dc3c1407f901e007c49d80b2801b0034073807f14fa13ac0498309061a0c3c1428c16812729e423d803d01ce01fc53e800d09d629ec5cc885f057a0ca406a8c25121e1fbc17e809281ab13ac53c847b007a0af419483a507aa0f2415b83a70a42037c3f784ad01e60c7c17b822680ff29e400680d5055601fc53b8b99026306ac3f840d594f229ec0068b9908f61404562803d057a0ca406a412794ee000c63b8a4b131a2fe46788cb1003d037e53c83a505f60baa06aca79007a039c16282a905d6024e18184ac80ff00345cc800d091629e415680e70586037c53e84f5152a071456286110f6e0ca428f845d07b2015c2708087012601fc551820d01aa049a06fca79007a29dc073866914f6217c00686e11442140454a8ac50652037c54a8ac5065229e40e282c309160ab400380fd0f6e024c4b3807f15460834093824f01a9037e30583c312b210dc2088b6b0c91035611d8039037e2a5a047c22f13e901ee29583d4801b29ec53b800318ee33c403d80e717f21c2c0bd80d514ee01ec00186690eba31dc0738bf902f61c2c4c6876908fa395c4f08d8f1b9629ec6bd8a7919e2176c42f891d17d2292c0478abf19623234094803d003e24ec10988db18ca02cc12a83a5001a0ba417586d30806098c1108525188623bc04b859c81ab2afc6588c8d025202d653c8a77000631dc73480e717f219a43ae8475016a363c6bd8ba114fa377c4c6876908fa395c6e58cf117d2292c00f893b042600640d682a10ee205240d0813500162eb45818e09158e0e9c00682f10cba148447488db18ca02cc1bf8de7034d02d653b87f112b2256c21b8402811f29dc3f8895912b610dc201407b9b1e35ec6788a77000631dc0738bf902f61c2c03d8abf191a2e84658812908ea29f453c808f040238246ef898d1cd2372c5f48a4b003e24ec1098019028a2c0c1cc877111b6319405a88db00f629f453c846f09ea29ec5168a770cd200f4369853b0cca100c08f8221045210dc2a782c0816b395c5d68161034204d40cb891b005a02d41a3837e816b35ec6c7893b17f2372c53c802d06fe01140f7408f94f201ec06a8a77000631dc0738bf902f626344f0866908de00f46c78e691b9629ec11c8d7b19e2176c42f8be911b6319405a80b9127632344df8ba1042604c40478a7900f6080453e408f9c123094503890f121a1e242878c43151a037c72b84750ed632c43b8850706fe08b40868b03175a05840d08135032e246c57486f5183e369436981090226088442785af1456023a06fc85f184a243c12d85f1143a19a451688d30a9e031462486df0c5a18aa06ac2b30572116c30840c5923a217c4f082eb10a2310c1a6820f0b7e037a059cc59045a008405940b598ca29dc0018c7717d215f44c68cf11962007a059c147195101ee53d807b144229dc37088690c160f0c4ac84370805006649d8ddf0031023e06f84fb065e1494294407b850211d472b8a77000631dc5f4818300521b8453d8a210a02363c7348dcb1af629e467880070c9a32c45fc8a4b121226346468129003e2e8449d8213035a) (ReplayFast.packedGroup 6 0x1c2c01389090252379c646846515d22e84011876b123622743b88b03175a05840cb8092805b1b4c56b4029920613640fd8512804b39a423a81c080431f4c5e4400d94ee1b841348612801329dc369853b023e00a453b87970cd2076c010821d14ee000c63b8d7b001a236c6328cf1002e269c3a78c8d0bba039c66386d30cd22fa44c6823f172226bc5fc802113b6372c0118a7b14f21e5c0ed8ad10e121bb4459863f047226fc309877d023e14ec1108009007a0ab403d80251c12377c1e7824d026e019c44e8b03073200b453d863f0f2e1b4c12b8a2d160208a44b987c501f20a4c27d8a8b0b222242016ce57067a29841a489970c0204e4658829a805325ac53d402194ee1e5c36986690c26047c29d811303b6236c1108a79007a002453d80210052395c23d803914ee000c006800914f2236c01e86d30cd208843cb81db022614ec08f80e714f6008401484751cae31dc6bd8c6519e2005c4d3874f191a17746638be9131a08fc5c889af17f2372c0118e69047226fc2ed885f0d6200b412881b1175232c441e4039919a0f3c14884f30c3604ec01c82af02322f242d581750106083420d82b109da2a3c0dd8493152d00e653b8003001a236c00482b701ce29e423d8c771af631946788017134e1d3c64685dd198e1b4c3348be9131a08fc5c889af17f2372c0118239137e047c29d8797007a0af4530820d069200e44f089f3132e18044dc812104a900b653c847b007a0e94477806f115e097a014c6690cca28b4595826b160208a44ef89730f8a13ec1e784f30eb60daa010ca770f2e1b4c334861314f200240e2802114ee000c53c800d001200f4369866904421e5c08986130efa29ec23782ad057a122c08489530c6a09641da832f0b3a048c37d83ae8043233404381190efd006608485ae801329dc3348009001a1e5c3698613005a35ec6c7800d0bba33c453b8003001207944c68cc717f21b4c3348be9047a2e4449d87971166184c3be80191bbe100c10e8a7911b6047c63281a318ee05ec3a78c8d174208e44df89e50dda08047048a7b1b96025403180230042395c232810d0ed62c0c09c8cb1005100b653e803f070100a62ee8cc71af6010c03e4021998e31643008021028e02fa012c63710be0ed41a686f904d900664f2863f0f2e1b4c1da81e10009002653d8a77000627843348e691b1e00343cb86d30bba331c53c82391af631dc67888db01ce00a43098c6517d2100c29d811f02262fe44d382330efa263401e80b912d602c4646844317222e8449d80191af6363c00685dd19e229dc00188db18ca1b4c3348be9198e039c5fc89e1131a02c45c8893b18ee00a44d380b9191a2e8453c82390886047c53d853b12d600f43cb86130466002473482b515aa117c22a845b1c1229fc04f86591372282456781ad004a29dc08f86d30a7625ac01e87970cd2184c1198665160208a44698973052613cc346842501b20ca407c40259cae11d45e4876b1b961dc4658846118b2139437a815516062eb401281a90da2243c65684d4804b377c02484f302421bc409c802d02c611fc1f4802480332cac07f89f31cae11f423a8dcb004606b401a801909e60a843b88149034204d40058bad160638241d2828f11de121c53188af04be150414a820c806b2784334899d0f2e247400d885b10be01540028089039a1f7427d847115e628940f98674804b29dc369800311b608843cb84bb084610943208259050e321c194400994ee000c7348d8f001a1b4c2ee8cc714f208e46bd8c7719e2236c073802918ca2fa429d811f17f2269c4c6823f01720a642218b91004a395c23a8a7b0012009453b811f0da614ec46d8a7b12d611d472b87970cd2184c734803509e632c4016403594f211ec53b803d04662a3c2878a630b3a22d408d845702ea02144b4400993e6002448783a51c121b440ee8ddf02c9002653b86d3000614ec08f89f311b629ec6bd8c6513c219a44c680e717f231dc01489a717d202e453c8239198e08fc2218d8f0bba0a645d08cf1172224ec6e58023035a25ac23d8e57007a1e5c309877d046639a45478a630c92167406580b714c203b40778219023632c440e8349006a05d405980c50dea06dc6ef8019034e2ec437882a1032a00241538166805b29e41d28e091af629dc001800d11b631944f08669131a039c5fc8c770052269c3698be901721774663823f0532363c5d08dcb004633c45c88a7b121e1b4400c8b03175a377c11c8443127606b43b587710f2e184c3be8113023e14ec11a8ba9005a246c0cb8e7f02a6068409a8869046e2be45288a07147e28d415282a7102e1b1c2b7402594ee000c53c803d0f2e19a436986130efa08cc089811f0a7627843328b010a9e00940728a7b145a08a43e288d312e613ec07c8293151613cc346859111c2144c09f40558f2e1ea40eb834c80671dc45d681490016024a013ccb11b1e33c45f4807e804733c45f48054801b29dc011800d0cd208743cb81da8047003453d8a77127e29e4235802314ee039c00689db0cd229ec27c8027055a06bc582829300ee00f4161882301aa076c13880db15a2093c11d87b907b2117428a84e105da14941fb86210cb208cc0924027804629e410084f9001a29ec01380330d0a117402c840310ce29dc3348a790be22b4421b86df01ea088430240598806)))) (q (q (ReplayFast.packedGroup 6 0x1e0c63286131cae039c5fc801309f2377c4c68e6908ea003402c828d1af20fbc011806700960482006ca77000600ec0ed85f10bde00142a48475000e23dc7048e5714f621a46e580e717d203ec2e98d8f0eaa004c6ef8cf1131a2fe463b817b0f06319405c8c8d149632c400f8213026e1dac734877109f2263c0e98ad309ae138c5ed846d0c261ee43e9803114fe01bc734817b0172323410983d1077e06d4078889d06fe2c0c006400794ee000c01d81db0be217bc00285490c2608cc00a8a7b01ce004c5418dcb00c60d141a1833f0fa6382401480070a2a147c22d84510056235421b8065108d00ae53b80030f061f4c6328e5717f2026427c8ddf131a39a414e847500ae288c499802b1306008c11d804f019a35e4320885512c100a60098a77002a00ec0ed85f10bde00142a48a7b0c2608cc3c1846d00c60cfc704834506861f4c014803b14ee076c0028a7b0c2608cc3c1846d1506074c0e8834305c61f4c0188177023a01bc46a8ad101ea10da014cdcb01ce00bc27c831714ee001419f864f121602a42f885ef0a9208dc2628b4715f2015c29386090a2600a401881fb0a4a25b4468402f805e23545688437042a03d40ae811d0b4100be27c84db09c629dc0028a8308da31941198e5717f2377c4c680031cd211d402b8305006200ac53f8177049e06d41fb8023005e11846bc406394ee0014009803b03b629ec541890b01522784073809909f2018c1b08073144a0a4c29584510c9e144c5a3897b15a2166414e88e680e723cc031406f94ee039c01d81db002600142f885ef0a9207a401540679bea14bc44186190395018e0028a770006170c04c84f915060d8435d82930bca04b44c98599013213e40028a830d76239c10c805080b30a341198a77000a00f423782b30f2a1a44051827f05ca2a3c10640498b8616ca009ca770cd229ec42f8005121600ec53b801303c202a41ff81db086e2b4436e8b4701ea184c00a85af0dfd004e04884f514f6217c01d800514ee000c48e88450a5613f41d3809915060cfc4f0857b11e6184c209877b03aa1d34151859904322a7408080e3047603ac1948013050e1204039802e80872314020cc7719e20dfc46d8c64807f02ec5da873880771e5c53b402b819e11b404c80e1005629940768013090212245d8803a801b2eb4006403b84f6149c05780408073382437882011321006e3cb8a76801b0694012400999560092002ca77001a006c53b800d0cd209e410e8a770cd229e446d86d30f2e184c119800500120b0c1a2834305c61f4c5e6401b94fa2c843908a7a8033019c106400d94ee003453e8b210dc214ec08f872b14f500360028a77000619a40048a79047235ec63b8cf1003638240738bf9131a05ec0068cc70e9e1774369879711b632343098c6517d226fc119823f1722006472b8dcb0dd200e46ef88cd068604dc010876b007629dc46d800514f200e433487970da6184c119800906862334010811f0a7608dc4f5403b996200ea01cc00d0bba33c453b8003198e006c073898d17d208fc5c88c7717f205ec3a78c8d1af600646e586e914f611d472b86d3047226fc08f853b1cd21ac42ed803914ee236c0028a790da619a43cb8613046600241a28343004100e612881b1175232c441e401994ee29e446d803d0cd21e5c36986130efa08cc0028113023e14ec0048ad31602153c0728001003223344ea8021810e176403c8a04803329ec51687c5003213ea006c0e700122b4c00284f509d600fc0068099079e2ac401a8329095a013418c8198801b003401f801b14ee000c0048ad3000a008453d8be91b9611d472b8a79007a31dc0738bf902f626347048e69064a19a411c8d7b19e2176c5588c65017232344df8127135e1ba4099876b0ee205244f08c25034204d43c5800b175a2c0c44e83550b6609f418683010fdd003601f801b14ee00245698005004229ec53c847b09d600f427a80e70cd21b842628a21001a29dc01f801b0261003604c8291079e09a400685b30f0608cc0618035065e00e4139403f81220012010ca770042275201ccc7d166500d61c280bc80430024002848b0586066200dc33f0011001653b800514fa27843348021133a256c4ac8437080500160108a770cd2001410e8278800b39a44c6802114f200f453b80031b1e19a400482391af631dc67880e713aa2fe45f48e5702f611d401a8a77000631dc0738be917f205ec010898d047235ec6788a7b0072008453b800313aa0024334876908fa27845698a79007a2474002833f00110016612878b04060d641f786d30f2e088400d826308fe22bc53180ab000a0ca405b85ab103a07d201cc0c918ca02e464689bf196202d201accc70e9e17743698797022614ec110811f047a323430989f308862e443be8a7b006a377c19f8e0904a5008653b8039007e29dc00187970cd200e444985990da629e401e80090192184c2fe8233068a0d0c01082e2807f29f459086b4807329dc334803914ee000c3cb86d314f211bc01e89e10cd2002453d886d068a0d0c56e833f0fa6236c1108613022619640bc877d007e1e2c1d683ab12062f3417185fd0b321aac23381bd0d9a144c10f8a87109a147c230403f94f211bc0bc809f116a0a2422a833100f2107201cca7d164209e453d8b090786256421b402398ee32c41328d8f19e2) (q (ReplayFast.packedGroup 6 0x1414503833f054a0602009c0070bba33c453b800311b6331c11a8ba91b1e26346e58a7b001a377c0b380390281003e4eb85e50f01000653b86d30a761e5c1048a230002026c4f88b690c72003c0b6401194ee00143f686d30a762ad2007ca010e59003653b80070f2e1b4c002800d00b619a408f81090c2614ec0898a7b10be0042006c00f001a001c53b86d3000a29ec2b28953117e2304396400f800e29dc00187970da600143348613051e076c089877d001d00463be879714f616bc05687c101121be437d8a0e801f29ec08486690f2e278402a80ad0f821f1c21b84530c722212006c007000a29dc3cb86d30cd22784089861303b61df42f885ef123a1ea4369874d039e02942e3873f14722da42048aec800f29dc0038669001a2eac56880d503b5003600380e7001a003c1e7809909f229ec0028b99061609a456985b309d6004453b866903b617c427c81f70f060df424286de802300d4194820d01c60df402680ad048e0662007ca77000e19a43f8800f15a2006c0ed400f94ee19a400a8005000e29dc001814308ea39a467880e7131a0f7c6328c7717f205ec53d800f17d202e464685d31b1e03ec3aa87f11cae278407f800d1bbe19a42f785f113e6372c008801315a608a44788a5d033e049c282816905de0532009ca7719e2000c002800701ce2fe44c68a7b001a377c0078be901f617bc2f889f318ee174c0a183df1b1e31940bd80b9191a372c00884751cd2395c4f0890b015219a402d864f1246004c0938116802b006c0ed401394ee000c2e8806902fe0a9c3bc87510d5615c433e4011828611d473483df18ca31dc0bd80b9191a203c3f88e5713c2174c6c7890b015219a402d83d31506043c36e819f196205a400f81171bea01a4440806704b1003e002800714ee003427c87f70526268c19f80ff08fa27840a1809914f6242c334800f0526001447a88f70a0a20bc41d87f9012e0a5a007c29f03b5003653d80050aee29dc002800714f600344ed8acd0039003653b800701ce003c28d83c90022001453d885f121602a4334805b09ea0e9c0068c2303b6247c48b85a50f1e150c5448561014202b410f82490a8207dc1eb85250906124c493805d14b2004c1c58a10802716b45eb81e703d616e2006c00d14ee001c00780e70a3613d41d384eb079219a43f889e1020600542f885ef07920234074809d01c6169418c83130026266200ac2490a8208342418319124e12b40f1849301de03b413d8a5917620342009c641176d004653d885f14ee0014003890b0152016c009800714ee29ec1f884f5000a003c27586690dc20054510885f121602a4073805b0792146c1d3801914ee000c073851b07920fc433486e1002a288442f8005121602a402d85ef0be223d411b8011133e113c4e082050436081c46480c706a2027407987c10ff21694127887f0dc6196c4bc815b0961006661181db122e0d4c2d28543043e1584056810b0492150429280110906124c0b881c70422161c2dc4013993615942f785f1122e0042007cdcb14ee000c0028007001a395c53d885f0bb6242c63b80e717f205ec4c68cf11b1e24bc2e980ff13c2113421e83df123a11f45f482450be2319452580fb017239a44f98755191a11d4658801f042601840078cb1125e372c0738bf918ee014c0098026801f08ac15087710292068409a800b175a2c9c37a800f123a20044038471115202b2007c9910086011444c84b1001e085c40e828a8027010c6bc8807001d004653b86690dc208dc00a83f5089d003653b8143000f29dc334803b000a29dc0ed85f1000e0244568800d14f61b7c3ef8366801b29dc01d81db000e004c00185ef0be2024456889db079e039c04c84f90f060b0c53d882308da0034569886704520c541d9863b01ea11742cc86af023a239c0dc817c801b004c0038a7700761e0c1618011000a076c2f785f10a92024441189db079e0124073809909f2003422e8b99068a12f4171852300be045432082830031003653b8003000a004c01d81db0bde17c4236800714f6242c161882301222b4406d89db09f20c5c0ae821502a204645c08437049605f432087c10d5e06345fd400794ee1b4c53b80030076076c2f885ef000a152453d89e101ce004c04c84f90f0611b40038ad310ce08a400685150a3e11740118ad1076618ec07a859904b204740be81b9038606f418d88e680470034228845d0a3e145401d8a7703b6001c47b8e09000617c42f780050a92395c53d88691b96039c5f480fb0ba6363c3aa80131bbe33c44c68bf918ee05ec3c18c65017232345258cb1003e084c09b876b08da184c11984f91cd20a7423a8771126622740118b031af22eb401e8267004a2ba46f3805306fe322c3d584670ede09ec42a400d807629dc0ed800711ee382400185f10bde00142a48e5714f621a443382291b96039c5f480fb0ba6363c3aa80131bbe33c44c68bf918ee05ec3c18c65017232345258cb1003e084c09b876b13c223c409f8ad308da184c11984f917b6135c4c784e303a6003456883b30c76156c07a88370b320964297811d113a2c0c014802b04de1e544008aa6805735e403f81391322010464481e903e2070c2af822480531ee43e985a0801b29dc001803b03b617c42f780050a92001c5698a7b10d223cc1148dcb13c223c409f88f71c12) (ReplayFast.packedGroup 5 0x1dc40a481a1026a002c5d68b271bce014c62c83491276298414a8d78802329dc00280010006001c08f86d30a7627cc2e98d8f0cd22b2c0358475001a13cc2ee8cf101ce2fe44c68cc717d208f45c888db18ca31dc00b89a701720a6472b8e690f2e184c3be824113ce044c02d8ddf14f6372c0088a77000a00040018007023e1b4c29d89f30cd2003453d89e107ba13cc20180e70f2e0cfc1e2828f11ea041c152813f103a01443468505114e1fea008c1170aae029c289813d0c6605ac3d0825915a614cc0334009822e300c053813d043226e40d981dd18be0ca42cc8d79006e2a3c17080708003001c2ee8cc714ee000c678800117222634073816e800300346ef8a770006001c46d8c65048233c400b89e7131a31dc4d38be901ce2fe405c8c8d0e92372c334800514f6242c054800113b61b4c3cb88b3049a11940048953079e183c08982210586004472b85dd198e13cc14888cd196208d45d4814b007e22741508013001a13cc53b8003000e1e5c3698005067e0a3c4ab898b054a207402840139c12004c6bc857902322812009c9db14f622cc126860f079e242c6e58ddf0bba331c63b81b11bce2c9c09c829b00da1cfc0c387d1146e29240c481850d8e102407b865a800329dc001800711b631941208cf1002e279c4c68c77134e2fa40738bf9017232343a486d30a7600243cb86690442047c00683cf0586254c0088e571b9629ec6ef8cc7000a39a42ec861509e611d414888cd085a10bc194801309e629dc36988db044211b453d879710d2000410a8151023208c44f84013802610bc1e78b6d180a1cf40238a910e6d004e23280130692052c01f889d05421dc400a852b1c122c0c5d6802515d2379c0d88d79031e008200ace69002a0a4424584f3067e0afc4ab83e70cc5005600a818f01f900567048d79160606c45d68c550049004e53d8a61042e01b2004c00514f6242c53b8003000e1e5c3698669023e100c05489e10a76044c004863f0a12068c3e78b47164a04bc2ad816d032215d451b84090a262a241c18185096900266588015002211d47348dcb000a174c6c78a770006001c46d8c65048233c400b89e70eaa00346ef898d18ee269c0738bf917d202e42ee8cc7047e0a6410981371cae29ec11a81ed17520a8402987711bce004c1008e09160605040044013800e17746788a770006039c5fc88db18ca2fa466382351752005473480050ba6363c4c680111cae372c0068ddf18ee35e44c886f115ea2eb401280810025005600684f314ee000c003866902261b4c29d89e1000a29ec48580a9023e039c3cb8869046e2a0c5a3844f146a12bc220851310b2))) (q (q (ReplayFast.packedGroup 4 0x1be437d818a801f004453b8003000a001c369879711b600340008669023e14ec0358acb0012372c53d8c65048233c400b89e70bba039c5fc898d198e2fa411e8b9118ee269c05c82990e9211d42798e571cd2377c19f828f13160f540838d79196220743748235001e04dc5d4829b03621bd4378822b15ea0a84019400b85220f3c7048dcb14f629dc00188db18ca0904678801713ce17740738bf9131a331c5f4823d172231dc4d380b905321d240028669023e1b4c29d8acb00d611d472b8e6900b6377c0058a770006278436987970cd2184c3be811301ce00142ab819b0a26004c152400b88ca1dac3b88149034204d40058bad1606227401f814b175232c411a401395a605aa008ca770da6000408f853b13e5002653b8003000e236c632824119e2000400b89e70bba039c5fc898d198e2fa411e8b9118ee269c05c82990e920014334811f0da614ec565806b08ea395c73487970c261df402d800d1bbe363c2e989f313c229ec6e580091b9629dc001800711b631941208cf10002005c4f385dd01ce2fe44c68cc717d208f45c88c77134e02e414c8749001a377c10981370da619a41108005023e14ec565806b1cd2363c2e989f314f600444f0847509e6395c3cb86130efa016c19f83c5051e0e3c1528a8f00ea029c2a0889d0542) (ReplayFast.packedGroup 2 0x29bc53e400792b229f2002c95b14f900060008a72800729d458b8a770a76000c53d80050cd229da002c2790bde25aa001ca7314ea00060028a770006001c3698797001a000433480e70c2613cc00483cf052229ec485801100160cfc560828f001e0d841c7809b151e15044f08a5b054a1a9c357873702be)) (q (ReplayFast.packedGroup 1 0x19a40068005001600b400480070005003e53b85f10019001e38086d4800b001c0028437001b19a413c8a748007000c21d400b84ee000e0018a7c8013) (ReplayFast.packedGroup 0 0x29d40008a77001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080084000080800010000000000000a4009000000410200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080084000080800010000000000000a4009000000410200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000080800010000000000000a4009000000410200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 58, 84, 87, 98, 101, 103, 156, 175, 183, 202, 207, 219, 235, 250] 0x4000800080084000080800010000000000000a4009000000410200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j17.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
