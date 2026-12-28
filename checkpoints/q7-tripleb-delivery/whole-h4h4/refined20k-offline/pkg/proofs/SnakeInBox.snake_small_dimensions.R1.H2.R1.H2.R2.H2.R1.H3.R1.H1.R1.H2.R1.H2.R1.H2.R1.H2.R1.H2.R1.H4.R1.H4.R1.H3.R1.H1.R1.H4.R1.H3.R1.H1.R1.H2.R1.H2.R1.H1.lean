import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe214426811) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0xb215c29847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1a61cc2b853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4d897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615429843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43d85d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b21642b855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xae15429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239454869)) (.fork (leaf 0x10117b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x19226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5602c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15429845) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11a804)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb615c29813) (leaf 0x122814))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee15c23817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d88f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18622c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1181d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2e45a835)) (.fork (leaf 0xae15429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe616c29813) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x10613f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xb615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2c45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc758723e)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d44a835)) (.fork (leaf 0xe616c2a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1e9)) (.fork (leaf 0x104a07) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x103145) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbdd742e6)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa1d42a853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642b855) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021c436831) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1a433863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe615c29843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d459835)) (.fork (leaf 0xb615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c234448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043f87d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10113f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb255d2b8)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10e18d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe615429813) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x117197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10f1bd)) (.fork (leaf 0xc21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d452835)) (.fork (leaf 0xb615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x102a03) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1101a1) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xbe15c29817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429845) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105139) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4561234)) (leaf 0x1de2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3746684d)) (.fork (leaf 0x101163) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1a616c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f89b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45282d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d452895)) (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2c857) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x15226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f861) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10813f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb355f2bc)) (leaf 0x1de2bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c437851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe616c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x104169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xc217c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21842c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1141d9)) (.fork (leaf 0xee1d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b44682d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xb615429813) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1131e9)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf617c2d81b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10c145) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d80a)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa15429815) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xb215c2a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xe615c29813) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb155b2b4)) (leaf 0x1622bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0xbe1642b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21e42c857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac419142d385a62b32167c2cf1599151e48f89b5133914ae44088548a53249417f452787be2ce41ed45258fe62b4a16ccacd062a0b62291c2d91599147e2d28ad289eb0e0c1be82f289e705ac27b44f195a61fac277ca8314dd13b656682e504520b52275c21b05b113a616c8b2f05a51376237846b0641135626b84d38b9a1682267c95d099d13464d389a115bd1096211842505e5133e4b083228137173404d8276899b047c0908320897f173c2d044b98b4212de20f841d05e512ce1408b1b04f912b656384af010603ca251c3e507d60c82250cf7d1f190db61b68dbc891f0db46dd448986da36e2243c36d1b6d11e61b68db486770cec66744598676333222ac33b1995114e19d8cc8889f0cec663434b86963302225c34b197d11261a58cbc886b0d2c65d442d869632e21a8c3511945106e1a88ca088270d4464f440f86a23272206c3511935102e1bc8c4287ab0de462043d386f230fa1e8c37918790f361b58c2086e30dc460843c386e2303a1b9c37318050dee1b98c0086cf2fcc1bd836717c90ebe1bd8be0875b2b1445b43a9958a1ac21d3cac10d310d2655f8348874b22bc56743a3923e26d44c9439f8f762d843dc439b8d9a21721c7c41905e50e362a6838586c60f5a1bac6ff0e022b7a02ac05500a2221c375436f815a0bca1b6cdb1000236ca1b4c9d913b60bfa1a8cc97065632621a5ccb5196e05b60b68ad0867b329458b8ca6832f334466981968677330c1978cc481ff03fc636400b801631f4636833d00160ddc1bc8c7d067630cc6218c55001631fc62e8c66867b311c5878c48867731b46148b031855002e1c2834b06f231141bb8c3706ea309c1b88c1706de0cf41a8836906da0cec0058f8b1f122e9a005c00b17690cee19d8bc286db0db45e6436986d22f6a1a8c35117d50cf619e8bfa86df0dbc604434b86f20ddc1b5837106e6316462d8c49188630cc61a8c2b18463044601838d06ce0d2c5f18be517be2f4c1008bd0871b2fcc36f8bee870b3174635437b86f62f3c1928bd086f70d2c5e9437998720cb461d437786d60dd4612436b86ee0de41b5836706962fd45fb8bef17c62f945ef8bd303fa2f421bcc37318090dde1b88c1286eb0dd41b9836f180d0dd61b88c1486e72ff40018bfe86e3302c1938c0c86df0cf41b58bf8867b0d4419e8be886a30da41a88bd886d30db41b48bca86db0db41b78f891f0e2e921b7c00b17650db619d8bc086d70cf41b38be6867b0d4419e8bd686a30da41a88bc886d30da41b58f871f0a2e8a1b5c00b17610da619d8bbe86cf0cf41a58bd4867b0d4419e8bc686a30d441b38f851f062e821b3c00b175d0d4619d8bbc86970cf45e2834b06a23e047bf8b9c86a3002c5d5434b86762ee219ec33d06963e0c7c08b9e8697002c5d6433d97760cee5618bb680172afc5d4400980122d6c005433980122d64005433780122d5c005433580122d54005433180122d34005400780122ccc0054005800a2bbc003432f800a2bb4003432d800a2bac0034003800a2ba4003400180022b9c001432b80022b94001432780022b8c001432580022b840014323958a2b0456d432195862afc56c42ff95822b1456b42f3957e2b0c56a42ed9566002a174caad00150b9e552800a85bf2a8400542b59392002a159c9c500150ac64618006855b230400342ab9176001a154c89500150a9e39d800685431ce4003429d8e26000a14ac70f000509e635f800684db1af4003426b8d76001a133c6b9000d094635b8006849f1ad400342498d12000a121c687000508f6342800284771a0c001422b8d02000a10cc67f0005085e33b8006841319cc00342058ca2000a100c64d000507f6325800283ef001c324800483c7001c323800483bf001c320800483bb000c31f8000839b000c31e80008397000c31d80008393000c31c80008383000c31b8000837f000c31a8000837b0024317800a83770024316800a83730024315800a83670024314800a83470024313800a833b0024312800a83030024311800a82ff184c004417d8bca00220bdc5e1001105e62b8800882ef15bc00441758ace00220b9c4d3001105c6268800882df0de4002415786ee00120a6c3750009052e1b9800482930dc4002414786de00120a2c36d0009050e1b5800482830d9c002413f867a000209ec33b000104ae19c800082270cdc000410f866a0002085c33100110426197800882030cb400440ef8302001206fc17f000902f60be8004817705ec00240b982f2001205bc177000902d60ba8004816705cc00240b182e20012057c16f000902b60a680008157052400040a9828e0002053c1430001029605e8004812302ec00240898172001203fc0b7000901e605a800480ef02cc002407581620012039c0af000901c6056800480db02ac002406b80f20002034c0730001019e036800480cb01ac002406380d20012030c0670009017e032800480bb018c002405b80c2001202cc05f000900ce02e8004806300cc000402f80620002016c02f000100ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b1a3b8c9d70e461fac199476f9d3a26a474d41b5836a06dc05e85ee89732b4c2e584b88edb2b4c2e784b88d1f2b340ca867c8d170c9c347868a8c9b2594326476b864e020403d4757959a2204357475595a2172c355464f8002193a30cc28702b21864309450195a2295c1b185008bcb0c9c04f807a85d30c9c17444bf82be1792004c009156910865698421097d1d4656682e509d5135626a8ad28e9f1f2c1058c8319021bf435f8131158d1d3603f806d08bd1d2e038809108bd16ae4ca8b6b13390b5656682d116420b520eac1d3162a07522d2cad30b562cbc2d240bf865a02fa2d4c5a915a516862d08ad289ef13dc56847438002228230ac9f3159d0ce619c861481ef03dc563474190ae2b3239fc85315991b0e19686c2867f000419f43a981460ea20a7c32b029d1cf619787408e770c9c03d40f181e22b1a07dc0fb158d03ce0798ac681eb03d456340f981f22b1a39cc325006913e627c8ad08e33140456844ff89fe2b4227ec4fd15a1060e197818280df000c037433386561c62003c00706651cde4fb8ace8e6b27e4567472d86722aba395ca7315a51c9e0048ab48e4b29b4569472190b22b3238fc9ef159d1c6e53a8ad28e2f29c4569471594de2b4a2d1c5a315a51c4e16a8acc85af0b5c56644e989d22b32373c3270d15188642a8acc8a1721445664413801218821b9c5050a162b72064c4130192322c6468c8319023174563812718da31c4630837307a7311c3688c4881930f4c63686e7158e31746308373188e0324624471184361c3e18782da87230e441cb82f28e1b2b442ea8ad102d60f52380cd050f8a341a37fc96712de2b7a379c065064119e633c8bf087a70f4c63a45b98b723d42374c5b91e9d1b9e1e98c768cc3198460e46538ca630b2372c04300ce0eda36fcf2b1e5a156c56846db8aae152456e46d9915a250a1f6ce2307da389236bcd5710663562360ce7112c639ca0a3c3b5028e0eda35fc7d304260c8c00283208d7b365c1898d948d7735946b38d571ab2352c5988d428d732b1c0798b0701e11ade4d489a507020ed235ac88110a11ac600084050c9d1abe36688508aa3154456846ab86c61402350c3bd15e20ee234fca3f14511a6606c860305b51a4e26889988d1b2954513468992be256c56f44d389a62b4a343c6970d0b2b1c07d8af101ed1a0e142827e8d032b340ca82e305ad19fe3a7875705fd0c4e4428acd062519f656682eb05a119ee35686ea8ae715cc569465582b60bd40e844fb8cde19c41ee446d8ece1da417f43f989f62b421eac5590c550f36192865486f31d8c3ad82fe86ef245448882fe86d728f44e9863486a311b42348adc8697388c1fc8e24867b265c5c88992867726944d480ff89ea17ba005c33d0cf60cec1a5837119660d441ea83cd00160dac1bb83791926320464a8c4718ba03fc6238c811832039456340ff984230d407f8c4919061b5c61540ff988630c46208c5718ce03fc63c43cd879a314462e8c6487ab31741ea8c6718f6002c64a467b832e337219eccf119de19ec19e8ce08cf70dc4657844b08b2106e0cb8cda86e3106c33d83d318f60dc41ea8c688cf732441e98c7518da323c6418b1319010f4e1b88c5d18c90dce1b38c4c86e30d9c1e68c5286cf0f4c33d867d06e20dcc33c83668cfb198460f467b8ca630ba33ccbef0ce22fb233bcda3000e369233acddf000a3782339ceab098e3ab2335cf210a8a3c8a2dccacf1e9a16e47a546639eda0ce47b7440b9eea00247bb43d5879a315c205865306ee30ca1e6c3d50cc619841e646638ca630c2330cc19158e023c60d419799a2065c566876b19a5197e6e98ad106ca374232ec087158d194e61480a3185519465698a7f0fc229ca327c35d07220cfa326c8ab1285192e09683208c9328fc51646479e0214247814645959e27d45c389f68c87099c13c86ec8c83085456e463f84fe09dc04c832105220a3c56e463d8baa18dc31dc5e30c730264190463782c617921c7c415071d18d65148b7b146118ce2dc8ace8c631b34317c8810dd5149e25183210096149a316c45b02861182315c36309ed18a60ca853d03a5189e4e789d105fd189602883d68b732a042dc8ad28c47087410f82f28c3f14dc29c8adc8c3b219c563804501e9186e56e830b050a09f230ccafd04c5185e0c5815903f6075a309c28702b20992308c16904ed0ba610f807a856b0ad415482e915bd139e06580cf05e5139627384e505e5183e26383e08c1722b44d289130c1329f449d4607927e2e1c4a042518dde094437545ef89460eda2f3c9f1159d1796143827e8bc709dc13e80b30bc30a2419045df947e2b3a2eec08d01e517664b689730645174e12f8af904c50c5656683150ba3061c27445c386b611ec22e45698b9e15a2294c9270a5116ce6858d208b5f355c1468d588b4f08ec14a82fe8ac72a3c2b142d185a22b322ccc55907b90cd679a83351e6d164659682d08a97099c2a544719ce211c4739458d880e16922c4ce471cb10cc675c83311d75161652a8a328aeb3d5c2ba457789ae16822b3c5671ec115d62b38f5e8ae716ac59585a08ae31bc45af86f28adf15341ee456d8b6e08842d3456b8f7e1f0c56f4569844216b22b3cf5b066e3d722b2c7fd0ff60bfa2b1ca9515bd15863fc87f705fd157e3a48a328abb2a345498ade8a97) (ReplayFast.packedGroup 6 0x34143e98d0691d734b469a48e586c6172c23245d99ce21764739426d82660c82119c94304da24ea118c36109ed089e118823305e50896112822705e5238e04a80be91c334143e58d0685c30bbc1708adc91bf133407a48dd8c8624fa34bc69701e5236e6418c8111b304c409b832091af0ccc17f48d59caa234e7348e7e80fb01f439d48d19b7e0e946e048cf83420b3a41ec0531079233633f8a28862b2b341758314919734d46a548c993821ab433786ea854f179c1538734918f2b341678b1f0e25196632c83cc918b1bd45b286ee91871d9433e48c18b42173a45fc0cd01a20bca45ec53d117701141da48b984f62c6413e48b7819a034441b48b185fe22641e64855846a2152457c8630e8a2172453c1a703520e3a450cad30b9e15ca44fc13b02722b7244ec761032a142a44dc50b16ea1d02140c28702be0a0244cc75d0eb20bfa44bc19105e5225605180a10dd5224e45188b10e85224625e80c7093d223e18682da8cb7196c1e6488b80721772311c2f30c4621b2442c9dd15a6138e2718ad091070c4c05186ea90ef27342b985cb15a121ce0aa8167029d21c656380cd1071106620c80cd05d121b60aa8185029d21ae3af8a55144d21a6144809904f5219e3488a8b10b722b441042ad8e6e0ab42f34859914e1d0a42bc8630ea6217242ac0d3105d214e2e785db0e491a2e34e868a90a329fc38a484b83fe010c0ea428184fe2c1414048478ea628fc51941a5871203440d245dd958e0bd42ee484586120c7456e4843868a0cfa41ec03901a2062439c483b86c20cfa2b6c56d15a520e656382f5010203ca0c6c187031a142a180c2eb06021d0241bc4e109be0bca41ac1cf163a0742419c1fb03fe0c82418c8e711d6179a417c30d05d6061c16d42e9813e0204174469f8ea61a7a416c2f502aa0742415cad314fa273438a41a58076069439c48298d8a1b9a413c9d513ae0bfa412c8b50e85208e4d489a5158e14f402283b69043269449d481d959a1d1443187208f332b1c07d8afb01e91e4e56885d50f2305a427b478f9db63bda3c6cedb1de112267668ea109111e2e73b8e8a8f13393473347879c9a39823c2ce291c7d1e0e6ff8e128cef37fc70c46758cee19d23becd5d1ae51de66ae8d788eeb186c6a3470b9a62351a35fcd311a9910b62168d208107020c67e46bd99ca33f232fc08319ed11e66728cf688930f443c88e7887a30f443c78e6287a30f443c68e4e87a30f443c58e4087a30f443c48e2a87a30f4435e8e1487a3197c1e8844908f2371a32fc65f1c010f4635f83d10f0e362a35fc6bf0f0a35d235fc6b30f06357a359c61b0efa352230dc61b0ef234ca30dc42d0eea348a227cb2b0b6a16c430d442d832e113c6864197810610b467c4083881a065c6734035801e0034192805109ea00d203dc3270196020c119807a8cd71f2c10586be8cc72b343ae88810d922142306c8910d65145e52c8a0e8997296445c432995561c2a0d7c329035d038e26580e2875f183428b436786ce31c41d7866b191110361b3840d0cc631ca2dcc7930b710cd619a879890371e4c3cc48199dfa3c42409ceff1e1d202677e8f0e900f3b5477447ff9daa3b9a3face970ca51f667368e848faf39bc74147cd9cda3a0a3dfce471cb51ede70f8e348f5f388471a47ad9c4238da3d5c4871c150db66bf836c8f5336041b647a79aaa35a23d2cd531ad11e8e6aa8d6a8f3f34a469e400b801634623cec00b1a2d0d9e3ce8367189d1e766258c6288173d9420544599ec6102a225cf651ed1106e7b18f688193032468043c3819233fa005c0c90016340a1b8c3c319d103263ce841b08b2112c064837119611e761e18cec8f370f0c675440b9ece102a2b3cf590acd16e67a485b88f333d1c2dc46e99e8a1ba23cacf430dd10cd678f83348f273c7419a46799e3619e2339cf190cf1198678a86608ca73aa4329448f9d4e123a198cea5066219cc759433186623b023c8ce5f0f1f392c3c6ce3d0f17389c3c4ce110d7b197c6fe44879b9e121a22acdcd08a9114e6e484528ceb3714224465f88f21af433a8dc30cbe375233ac6751bc51af66f78df086db364c1b644359b2210d2207cd8d081d19de6c483d088f31e1c23c86771b0e1af46cc46778cee369a3c3cd710f0b356c3c1cd450efb34bc3bccd1f0eeb3424227ccf5085b065c671440d990e0eba0cbc66b032e113c2168ca9190a10320cbc19719a919ae63786639896317a1bdcbdf06f512865ee837a8817128420586631ee5102e2058f7a8943128433586631ee119ae2058f78866b0cd4799866b1e510cd619a8f3c8cf319e4798866b1e4d19e619a8f3a8cc31984797866b1e49198619a8f388ca7194c3398eb68ca70cc4762448f891e19cc75a448f86623b0a244c4890ce63ac2244c3311d7d121e24384890cbe3772244c6751bd5121e6f78df888ab1154243865f1bb5121e33a8de888ab37bc6fb445388a6115432f8dd888ab19d46f344539bde37d2224c44908a6197c6eb44538cea3792224cdef1be50db61b684490d7a3682224c6771b5d10d624784350d7a367a21ac6771b59103e244840f0d7a3672207c6771b550f4624383d10d7a366a1e8c6771b510f0e1e18455019232b422443c3832e33621d7c3af08a610d42078caa875f065c66b437b87a2194c33083c306f60ebc33c4773808e))) (q (ReplayFast.packedGroup 6 0x2bfe260849e8edf189c31a45958ede1ffa2c3cb4b122e2c5c57f85951332131c2be8b15160e2c4c2c389b908ba0d8c5684189818606244874b1d832e28e42d9820319e52c5e2ca857d15fe2c5403b89a90cba2b6a589c06d00e60982588cac7010e1a1251bce7b066328dc7478330961f24dc28549ff93fe3c0a583c07f014a098203bc07701120982581c02100320c3c2f1426b8f8209aa49bc7f10fde0bfa49ac935126e179a471c021003e00642f088e295b3028c56c4b018042007c46d8ac695fb26f44c942f9959a0be457e4aff8b2a15f432e825f05112bf63108b810e7d2bee3138af991521d0a57bce23168638923c5c78b09112bc656985a3169216a2577c9bd0dd5075e0ec8af303ad2bb60c7819305e52bae1bc8a2695d31ca451f85e695cf05341904ae584ba01e41314ae39a963582206cac718ba1032570c3690e850026446800891c7133447145e1850e178256dcac7008a0bd40784ad9817e0a220a2c4f7028a13fa56bc7bd0e621ee248eca4f14a61a22208c91d12420bfa1b9c411068a0df40494125959a0bfc2b286d30a15048e091812506e6133256ac38107192b2e48989c0859f0b5c58482ce95930f7459b83da958b244c4e04ac389b220ea560c2f309ce1ce255fc50f15b92af62ea8610957735bc1668d6c95730bf4172852b8a562b3241fcd57107e356255bc2eb03a50ee61dc8b35076d0186030806501e10846106821115b92ad606080c305e52ace2558adc956326a4557c1470dca0c82556ca2d1dc52aae046860a95530d1c1904aa792ce2b44552c16911e5153e568854f09ed14462888ad095471b5436982fe9543056c38f4a9f952e29da22fc461166e117a54ec9a9132929ee53d8ace95370d8c568408f811e2b1a548c53d14e12a064b38003064129ee30a8b6f0e6929ce001847b064129c602281d08bdf0e042f7416782ce13da4eac0bb07f121664ea885894df09fc57f827a94db055417a825c94d312bc45e4a67841a08441a84a5b80820c8240ec81d159929660918006903b21f440e4a57808a15041da492d81e601dc07a42138806034c25d892c84173414683820b04260c82528c4c50142116a526c1d1016e074a05cc25d01720982525c16d07f12926091812515b9054e0a9815d029d210e2028361108524be0b783209207220445747f5807a064c0e8440d86ce10344978c6c8ee70ecc59f83ba8dbf26f43668992890726a42638483133914ae366852a8cbf0cbc191442d894233cc563890318ba197c2d9897b085916e636f85b88edf1dbc3fa44898ee61dbc24446618dbe1982198c76f06611e6e250879a8ceb234433a445391a2114a22ac8d108a91eae46887aa878712841e1437189420dc2041c37b0942020a064c4a101911dd6250837b0ee91ace250837b0d650f461bd88d109420f42522c37b0942197a51cc4a106f610b20cbc4a106f6065a206c4a106f610321b3c4a106f60d9a30dc4a106f6186c6a6479f80161e7a40dc6df10350cd636f83348cf31b7c33c46738dbe19ca403c773100d1ffe3b987fe891f1dbc24746538ede3a643294a378ee63b42516c7731da528960b4814e94472b34187875094431b1c4938992943f0bcc1c78a1d86c2116a0cfcacd0cc622043af82ff0d8a142a0cdc19b033e0bca35ac6b51599286e0b5827e94332b3416b8b110a45285e17f8919114a24ea50ac1a703520bca508c7650d19283e2d78d64941b28d451d8ade907f210441f83229413131c4dc89fb86c6116a4fcc8810ebe21721b2c36515a127de49e8b85127d246648c891b05fd11f623e8149064127d656384a913e700ec07942a59aae0a946ac447d88ea11f456e49f187d601041dd49ef95a61fcc54b872493d72b3417282d493d3056c394826493c32b340d089df861a0b5a4eecf0112ce3c0a4ebcacd061e031438949d3939a1c6a4e5c9a90952266a4e4c3e707d22b724e3c4a306b20f824e2c08d011e24ea4e0c9a51329199656380f515f203e232bc6650cae0f324d7c087051209922eecac7008a12bc2ee42378fce08dc4d6c30d0a4526ae56686210e421b242b249918a262b4240bc715102e1c6a02ac0550e711e663688798931b131c4de83d6931728f4518498982aa09923cec8a90bcd002e250879d001633cc101400b8786002a3b9cec7110a3b22250cca502b6329a1bdc37b0ee61282373c6c70d4e1b9a4c2c0c5032624a24c1c1951303153429a465b8d9619b432d497d958e033c175803901e525ee3808ce092e32b441b189698a9a13da217c193121d109e217842701e500de02480370e710f561ea8ad092cf2824503832292cb26a425285aa862b2b3406283148b330d8c2cc49638e9a1d2c07d494585fe0de44984941898e26e423249318d9619b41e6492f9906049c640492d894a127a06ac0d501a62652495c6c70d960bfa494c051121d248e4e68a76921f00e439c4201840207f437542098de208243754907952e175c23248dd9486157a37dca49159d024e1af833e80fb024c03e46f98df61be456f424f849e2372482c7bd0e621eea1f9c3f30641233e566830d119d09ae3de8322849f09ac12786ec86cf31741b349038942011c1bd48fb9c5a23e67018e1681ef3c045048f0280bf03dc02f80f2840734141018d0691eb39c42408e7291e72b441fc8b3909fd23c676f8ef491db) (q (ReplayFast.packedGroup 6 0x15b249cc2f311bf027c22d48b58fc61f9417f429b89460a6c4e4489592722e4449e485382b62a4240bc9a512851ece0d0888e8f53023c046893c8dc3180c598416795a220dc1b181668ceb1d9c199465f82b6179a321c47b12da197a306c3630baa294224ac0a109d5099e1d48d611aed07962cf859705a103660f28aeb124e2954513876510d6276c06c892b0a2e12540f289bd13b62954513876310d62b341338ac6892b249c4de866f159a0b8c24d82d3062612542488aef112a08f4429845b06c62b4206cc1e515d6249c4358acd0c1a1b4406c8afc8c1b21ac566830f14aa289c3b2849a8a2f24ac57e44eb88b62d1422e449b959a0b8c27544358c861c92207cac70cca03ec4d489c487530bf4207438b85fa19d21b6c2fd08690b9e17e87a885430bf41b64245958e293446f41e583ba07244ec886b159a26f431a8a5516ee28441228ac704ce0bac2a2849b03a2056c5268ab703ca276431a8a3d159d099e0698b7083cb2b3456382eb0a8a00040f284a9125a0e2c55741e5959a2b1c175866f0a8a24944ec81cd14aa16ac57e8bc90dc203d4079892d00c6023c1908005179a2f3c1d281490296274c56788b5134229f451a893d0c2a099c173866b12ea25dc4bc85170c1a282c1d482a1102e1ecc0f284e889372b1c022438b8716126424d8b728c872dfc38d4245848a26f449289a9133a12a456342458cde26f44ec86350a8a29545bb886b159a0774508892503922b1c1758643158e01144ec8635158e21ac56680d314aa2ddc175854514222adc079892d03a2293412282d109322abc51e8ace8c872e9c5b88045156e03cc49681d1149a03d40318321000a2f3c5e683a502b6023c1228acf0a4629f418981e5020a24f430a86ed0c862e343358bd2979b2b1c0228bcc97a70a843d94bd18bae172c38d4bcf868e2f361f283b28cbf197c19049db8396276c5754405880a0d4c19f4bcb94aa0de45194bc99352244c2d54bc795a20d8c3aa80b509ed2336566822905ca23325e2cacd0c02233a3b8c7330ee12bae52a8aea9787131c4a0807515cd2f0656687590ead2a7e48f8a9e977f01a4035845a80eb119403a845a977b172c2eb872a97770b8c44744ef95a6244c277472393a21c8a5dcc22f083e02743b54bb78d823972475cd650d761b5c4754bb58c6629fc12e4b098a22264419049e1935212a44898994919f2b344f08b09119d2a062d78d6091932644540481d910e23223dcc5b506710fce3ed881c8697388c712834b07e515463dd87b90ce215441eb4bb38fce240a540c51115012ec603b8b10975f021c07e4bad861e09f4059827697572b444b4854d160702d438c46a98d521baa471c08711c525a64b48ad095cb0b8c5724095812a2c0a2a7cad102d6153a5d4c28b050a2b724eacad102c627525d3c9a50b552e96143816314dd2bd61f08af507b92e8e3f587ed05fd2e862ac805707ad2e7e56382e5173b2b1c08f8b10956712c455944f389e62b425c9c6cb135914662ad8519145d13ce2ac84f2945b2b4c4e68b0c85fb361417e8d82819328b40648b2719f503260648d12964f34146838b2719e52e3e71d89171c71235e41388d6971b1bf43818322853b090c14e82fe9653087426d8a2484b7023417a825d1652096a5c5c05b006607625c4c9cd159d2e1e56382e512592e16356820886ab0d5419f44f395a2173427948c38332230a362c6c50d920bfa5c0c9cd0aca29da045c3210bc2022c5bcc077160e2c4c05f4b7794622ddc5134b7599c21af46878d11040633cc23c4591959a034c17582d3959a1644169493f935224fa5b9cacd05c608941684b718da214a44c94b6f86f21ec2447c21b111d2db61988b679cf639f43608e5d0f0d2d9656682e509ce0b425b1c26315ca02f42514b61811a0972598cacd05ca034c168491992322bea586c91309c526b648f89b91325233656682d1161a0b5a271ca7d13590f5656885cb09c60f523d3ca3f11991e8e3d387a31aae35646a78d4316612d7e30084e50b412d765678a7f0bcd2d6e4d28913133d2d660088017071e0d7425d845a96af131c1ae845a935b2b4c38a8b830e35201e56681a113591ffe63683d306cd194e329880688a7194c3ff440f881e114a1e1c3c31a2528b60648d14900f28b44034487945a3b9222ac45511a2121c7064b5588aa3822247c4551c0d037674a848e81b7036c06e455b8ab62b4217ec2fd158d2cb63138b2c812700540494afb839a2bea4e9c9d9074a1d0a43bc60505ca034c0d0888e8e8f221443b40f9935203e2004ca530011196e3a3865a9253274c56948c3818624a2460cad106c6156c27b48738ebe230a42ac60310a91fa63f38ad30fd223020c4c7e50d2220a20c2c18510e5013e027818886e7137c1b94859924a216255fcf011e06191c55f42cf859e2b32217c0cf085d226e44d8acc874f023c1d34349874a0d2235ec79b0d792d3e2028466969b2b3c53e82ac96972a0c38b4b47952e1c5a5a1c4d909b60bca59fc7e70e292cee53e8ad29673135c5684b379d26123a278cad313b613c259ac66f0f611ce602987389667150c19c4b2d85fe0de439987dd0e4503e6563803b01f1024e41b80929657273453e871a81bb03741794b21921a2b4a391c72306652a2618784b28e5b2a243964b1f85ca098258bc0f9161203c2574cae9159d) (ReplayFast.packedGroup 6 0x1d6c399872291a3205c4684825915220924cdc8f50642259e738847b1ce523462d9897b06f522ee7388e7311ea29cc2ec4883915a24ea3e5c8a912751e563e587d30645193e0aa8b288bb7176c2e6871a8943105c2b94489896e193a224c7950ae90f4e4dc899a86f7283c1e98b1c85fb2e3c1e98a0f05fa1224468837b09421124745442d87a6283c2164785971e1e123dfcb8f0f7d16265c7858881070f4c041477587a6283c3ba46b387a6283c35943d1971e283c1e982fd07a1205e1e98a448fd30f4c5078a38832f0f4c0cb436787a60d9a2d9ca0f0b65186e50783d30c351e7e507879e8017283c0058d291a7d159e5eb85668aeb2f5c2ba474d971e390a166ca0f1a4d0b265078d2485872e3c72242af807a00d20a9c4a91179053e0ac81d7017a098a076cb09065a259a075c163050e18dc441827a81d32b4c2b9822d096d039e02280f08153056c30a8b991541018605482cd059201841c089810a7901862ea8acf0586033c16680a90d9e0b2415780d30196018407484b9139a1e9c4d684e706c6039c56782c3019e0b3405486cf05920abc06980cb00c203a425c89cd0f4e26b41b184b70b5a0cf426389bd128213d402289e100ea053c078815309460c8412987e881cf205c07680eb14fa1d34514884d0ed21d9c073474d8a8a28f45268ab709ea0ed4557812b0e99205e02289e101e11fa65c583de8f4f28fc3a98a288ee715140e940e9944a0552054cacf019e032c16182af0592221441b881715a602a406780cb106e2b4c56780e9124e1ff441540e9827a04fc00080cf019620dc5698817110a2b3c367846d021228a42a289e1117502a6273832b015203a456982af059203ac53e87e9124e249423687a70ee628a23f4c715109a28a42a28a3f03a103a65da877901d228a23bcc545147e29c23b9c54503a11bee58484f88b872b4c489882a8a9f17542a74503814a0542221c66f14aa1ed2220c77907510af60b687b082fb1514514413395a629fc59f40e9909a1da4073c5290e2902ce59e83b280c3033c06582c3059a0b240be80d300c20b0c15e86cf12260d8c56789cd14fa2f4407380b300e22af43f98a9f08ba131c19e40b385920abc16180b301ce2b3c4e680e9026618d20becad3106e12e441b80e882a3131c4dc845c81d328940aa40e781a6244c5678a7d016627345e886cf06c62b1403080e901ce033c06582c3057a0abc16484e709ea05444e6875f147e28a20a8c5c302fa05c4526854502a105f653e89cd00e2022413e87f3145a2a7c25b845e82e30c8425183410775054e4898acf14fa27345e886fa826728fc5a24109947a273451440b385920b3440b854d070214d429e406182661d4c0308885102e2b3c51f8a2880c32b3c36782c9059a0b0c06980cf0baa1dcc099854d02a6110c51f80610dbe24944938bca80c31dcc2a680610baa0d8c084817b016603bc281410985921dcc166854d070214d41b18061021205f40b883e10986187a21fc87f0fb6215a0a9c5a1097210fc48b844102a62bf40bd838107c11dce22181330ea62b3c51f8a2888870184084817d0baa034c06782c3057a0b341648acf139a110c2d089170dbd110e1b1809102e2273456985a10b5212e42da843f02a61b6c3aa841302de2b7419081770fd105ee048806515cd01862ea8133012205c407280cf05860af416682af05921b3c5678753147e0184440817b026601845678a3f110a18d20bdc44304ca2c7c514817b139a2b4c2d084b90b6a11040a980a709ee0fe40b7826d0db51cde26184128887110c42b40618d9e04cc3a9854d102e2b3c51f82af059a0af416180cf01ca17544f4809101d22f6426389bd06c61dcc1328b1f0c6601841b189cd0972029c4b4406194661cdc2808b0900c21fa25ecc6cf01a60cf23f4c05907b11dce48184438fb61fa422184b28267175404880e901ce033c06582c3057a0b3415782c9159e04cc5ec8885106e205c5a2877297b30b2415782cd057a0b0c06580cf01ce03a40998acf0122053c1b185c30df60c825a2c0e901ce151451e81d1149a074c55780a9027e139a40bc4db09b2139a3b9c913105621345144151949a05743af851902a213e237dc15d0df605640ec46fb81620fe22e1c06303a618a42a289cd0c6905fe4e6898a82bb037c05d81d882a302c405781d8829f11ac0a4814d08f629f4489814f0ee60ecc2a289cd0c69053e4568816826702440b88ad3106e16842d484b9088a10fc5a289170882110c319817b029e04cc56788ad134a250c11985c30642018c0e981d90df6029c55088c907f104ce0a8813300c6074c0bf854115ba155c2094151864205bc0a4814d0ee60ecc2a2875f0a0228aa0a7c15d02a2053a5a5cad312262d2a57bcaf71c1d2f5e5688f530bae3d5235dcd510d752f5644c888110b9283e68d82231a3909266a18d4f141d08ee124823b12790ee603183208087010c1f583b897a7010c2f74bcf955a3be244bc199112d2f363be838a80f7027c204807a96ff0bcc27384b70bc92c162318b0508c910f626e840708790a4e6ab82931ab12dce3f38acd01a6061c175823694230c3c0ca82eb018a180416d4a0b85ea26ba4edcc8319021c1c3828ade88230bfc2088742881b0f4c20649d99a6e352c54049d3934a25e61bb85aa92db123c70d456d8b9e101c2db851f16a6)))) (q (q (ReplayFast.packedGroup 6 0x75246ace3111a912262728488985316d461442ab85560c8a327c1910c9d15a62db84070ad12b9e3198a7d15e10f2e57383ca88b3293419041538712054a20dc41b08b1237e2e788de9867172c07484b88f93320c5c68c808f8f1f1c3e48ade82e705cc56e4825939e2092618c36708f130be70d8b339c620f0a4c5c98b1ca1277e566818713bd272e4e580f4896316d42588b32985b011425480f2985716dc0468260985316c4524489f9906227c640404f809e0bca522c5bf14891a0e181868288ef061c16b4211890211dc1084b6d8f122db2374cc270bc21ba41904c2782de0d5c22e47718da62a8c44c877097f7012c0374be99a5a34d435f8bfa97cf39ac73f420f9a0a083c68343ff9a5a1acc5e685ae87f726e43668998800f081c003429b97520ffc1fd429985360a644e44bc397ce34125dcc18f12152dbe57684e88dc7221c37186c712561ccc5b748c99e0223247814bb3952e248a5bfc373095a0bca570cd050f2a341a48cc6690f69059e009800f02cd1efe0e481dd123111560e481cd15c10b9e173845485430a8422a47ab85ce1eaa2b3c2a10f55112e2b3844a8837159c20d42c385861efa5afc2c31cad0f0e1618e54859b0f0c16640c981920b321b6cd7d06d90b2668882c88baf175c568433b865a0cec1194b57844e2dfa2a8c39f0aa12c364dc8bc295f72d7c569490b843a2fa2357c6af159916362c68ad28c431884566482592162092508c2351421153e2a78ad08adb15b45694a0f8d9a2eca43bc1c915f5024e00880928efb2c34569469193722d5a28cc21b10ed129e48a8690880b150c25340c38fba283a01ac0c3006902a60548ace818303045dc4343868610121f9c5450a310eb61f98acc853b0d941d64205840a0a7206bc19301ad0e2e3be838a984b0cc43c48e7a8e1f08d43874c198ebe306212dc5b704b5308e117808104b930166418c81180a236a5ddc187177530860ac81ce983f21f460ec7db10b9306e13b807304fd306643e87db0a15305e6b084408daf1b5c4ec43fb87f6178234cc235061e1a6260acacf147a22b42f34c13934a26e44cc42d7959a0b8c11482d6982326e45384c0f8b661afa303c9a9095e181a463cacd061e08d4463477d8eea16bc3be4c0d934a2672605c66d0f612dd64dc892b13312c7e25183ba93c7278c58f48d58586235459b46ff96ea0b22361c6ff0d851d36717874c98132b1c022861d01ea0bac3904a738c0629ca387caed0e1d262e701898a94731d7c51c46d78dae35825bec4a3077d23ee47d8b7c8f730d8c3dc4c0789be13845768be48e9f029422e42af8b661d3c683409d898a027206bc0d7055d26c64d089b113390846108832083131a9c0c446d78dae350a3a7cce10e9d2ff65fe838a980b00145c64c0383b2056c2f34c0195da0b42357c87f0d5d2ffe2438ef894e712ec1bf8a7297fb2f643be47859bf6383c1f687848b83170428f4be5959a139c33e498b9c2e2f7a1e5c3cb0ab62ff21e5c75f07962b3a09dcc83027632021e5c3cb17ca156c4e6898a97cb2b441e5855b17fa2b4c56682e30baa1d945ff84170c062f942b94bff934a16aa5fecbf3159d2fee2d78d6097f326944ca4bf79ce239cc23b847f15b9128656985cb09410d46201835108c92f96566822909c2137c5f2474f8b660dec3a78d0486130c243414bf59af60db25f8cf0116123c0a321c4810c85129e2f584a705ed03ae5d280ea943b172c17984b714390f2e56783cb0ab61d7c5f946e1939a03622f2cd0f05910f2e563804507960f044d484a90b550f061e083b487970f2c569855b0a8a2b3c4e68a3087972b445638acd04520f2c0c9818f17da00540408b7e87972b341148ac715a217945638acd04521b840678383121e0f2c57989a90b5517965f8841f0102032c2f24bf394562e645134bf1906e2fa45f64b898a8a2e245174939871e24e25f7c8691611138e56989cd09c52fb627a8be097d722ec51b409d883e02725f4c155144916362db858c97cf19ac6834be581b60b4246fc41f11bd2f8e04c82828d231a443734be1896e024c1794bdf9c5a1d323f6cad315061fb438a4bdd808a2ada54ec6d115890f061e083b287a30f4454e83b487f70fec5d44b1580e6029422f47df934a16aa373c7df0dcd288e56680c51445027604e845a84bf097c58a826097b716cc69b4bd98b661c2a5ebc4dd08c11ba605a827a8cc339c473988f50c8515d633086e90ae92f465068a2e9797381470b464392e6190a15ec2bd04f52ed63858bcc975b385c7328b8f9c5a2df63a68e50910729f44414b4585c6061c0eb46399a0a341c105832d0f291186232846106ae18e21d4cd7707512cfe2d98d371a9524be2328075125d2ca60508bac8f7301d425142f785ee1ee2579c3bd15e60eea58fc9e512852c764568a7d04652b9e2a68ad095433c040768f02908f27344234a9f8562250a136c12d04d9122624482f2806b00ec01a4a73882e12a4069849e8e230bec25887b88ccf031417287108cb3199c32c4a71934a267a310c8810d6a2df43104a458b6216a23c2c7830f0911d606986d115f90f4625483b4852f355c14b8d5885fb0bf41e88e5d0d821e2a140c2810c7504a604b812908ea02fa199c41709522242182c73306650b7618282dd05ad28e643e885c91a333cc46848fb9c1e37ec1f688fa941f) (q (ReplayFast.packedGroup 6 0x6ae56687610355038656686cf01c1063643f818c884b0dfc212449f86fe127a3f4c9f5158d186e3f4861a833700440cd4c4595a2058c53780ef11e530ce3f48c7a985b30cc5694bb3923e2eca390c72115991cde39b8ad28b8317045694c1998962b4a258cc45158d0bee17d84b0972f30b45634a45948a2b4a5c4cc19159929d629e8b88944b138411c8a24907b2b4c3958b970e2908fe53a8ad280fb107c11f80cb00f90e561ca883c88ab249422a4c47988e1bfa651c01d0032082a650c023003e082a64fc5d508b919263a4864895f3011441647698ed211b43b3837715f1011e02380f286df27346474031827e00c41b74c9d86d62b3a02ec3e100ba0f5a52fc9cd0265168e111863314be168a304c3a5068a18225b3c3a5138903765b380dc950f1ee41b183e0950b2a145438ade908b16d44224c37939a2b3a58dcad10e322c6c27e46c9959a181461b462f8cda1b243174c1192123042131c2211752098a64dc6cd193326f419e4c9784461f9c3094ba18da2177237bc55900ae31cc5d041278dd6049c37b4c958a7a2f724fac8bf13ea0bca5a3c9cd0f4d27be569891f168e2e6c4f74c9394fa3192648c017002212dc2e7845a991f28f431a4c8d8bca1c0437f4c8b832a1d845664b03960613da644c2290b6e02e2552cad10b9a2a92642cc85003e2de2643cad106c62eaa642c5e10642174c0578a6e86ab0d041aa4c7f958e010409080f498f7186c1d443319cfa0cc2200c347077d0ff65d2852685370a1c144829b07fa10041904b53974a2bd619084a314d70d6457a465d8cba1534568465d8c022b342ff86cd18f615fc5a9886714d616ac4d4838118fe2f4c2f0825f0cba2f1c1904bd38a7a006400d8bd298ff0f941ab833d137a183a433cacd0ebe1d5a1f7c3ef1751019e033886698f717fc63d89a50b5531ee3008925124e29ac63d41d583aa0c825b0cadf140a1d525aec2f516c111fe3948b5c842311fc10842a387220a8a63ec1490282250263dcacd11321d5a178c2f104c531e617a85e116f205642e94c77816a24ba21ec347087931d62e78a5098e72cf41ec45a595a6172c41b85a498e32b1c257892c96ef26a407345d1959a0bac2e847dd85e613d40cd4739910a2ddc5bd8c5b159d0c163ee83048337066c39c48eb9a6a09246a888ea96df2b341758b6e81cf2b1c17580e698df19c4337838c98d71754233471d83821c7236bc4bb0d670d8c03a461b881a1e6c67d85e51a6e186c36b86b298d3136c26c88be8a9f2b441b084d90a9d319e2ea84190c9e287a632cad312261c5262dca3f14512d0605180a10c61219e1ec8b4107bd1cee48a8866831b1f6c0c64085810a1cea12fc2230fce097a627ca4d07712fa611187e70cf9275e56682e50436275a359c40d0f3633ec2f284790b662fa469686b30b5e11024c1c53d13053076111822911352fbe50a866680a70e0402948c395a629f44614acb810203ea461c8270e29187e4d285aa887f2f3418ec7850f0d0c2606f80b503f10a2e62d832084ef21fc60e413d8d9a10fa029c8c3159e2b1c386888500a61df45698a7d12261c5438d85d70d9a313c5658555034a088c4428acf11862b4c53e813d15a22fbc0b584db09b229ec43483091152159419282f3013e22e413b828b050e178418e84a315fe187c35040538e1a2b1c56884db09b2014a631c5090c89318604f8ae295ff0f9463047cd8b121f32461c70d09ae2b4224fc4bb082e127a29cc5e90a71130626384c106791096254842515fd0a661f283eb05310fd62f083f517510a8e46182f2853f24241514299853e0a62630c35707c117262e484c908251c1664187051901317e1ac8320827b0e0409e4b6995a61f9c277413d8aaa2da4386888518be04f456989130d9a0e945678a7d14f61c5438d82230bae313c0d28bef95a20d8c0b58bef09f104f6563870d027a2b4426d805298bf1c344428b690efa2b3a5bcc5e116f20c8262dc087017d014e20c805305e52d1e56987f3168d31460a58c5098b301341ed4c57959e315651f89cd0bcd1426287850915b9314e36689b916b531460a084f896572cac5694b15962a0c82147c28f1391313e4de833c893f22fc254849e854726e43668992853f0a8c14f8320989b26944ce4c4b89ae29120c2c22d03092f1e56885cb178d27fe4ff8f0096f3021c5bc46578cae0bfa624cad10b9625c2384c1370e111146228844d07ad1cde11085cf0a3d171e2e387368c3f12d430f472f891e1cba571c5cd02d609da50dc5cd14351c4669a8ae3075114e629c8710988f1af438085e4985f21fc33d4b698e1a135c568416795a2172c0b341a5809a0fac564405380a6069239fc4bb093d1c863f388630e7e2da439042579ac20db2120c2410496147a123c257048e147a2e0c5b10b8123562478c2e8e5f386c46a471d8e5e1c7446b4c45808a12a407a4c43960e0c82620ce31058530fe2a285e6953318044898ad2936f0bd45484889881a11e23e8c045031e20b2344c4cf0fa21a22393c9b7153222243934c3d946228ac3b1836895df19bc5774bad9c062eb2225cc6d055d102e225840a914b22944104c118d9a30422d6c5cf096e16b240ec6d1018a207261dc36d05cd30e63378250840f081c190421188f6084257fc0c715fd302e4408c0a986f2b340ca8590986b2d5470d41d5807e) (ReplayFast.packedGroup 6 0x1b9e2d589a91071188e43185df8fb61b3451c44f3881a1e6c064800b05d633841578d6f0ace1e8c69c8d3b1a5a340c2d7821b030e0c343d289df0a46350c06584f304362f1456987e10b862b3a279c6231966086c3cd8ce11a06177c2c9816509e6139a2efc7e10f02177c49386e710221c544e68ace8c472b4c568816b106e13cc311478199c224c43c0870d110a28a22efcad319c20da42ef8634855f0e0c2068d1b081a1e6c064800b070600346b78d6d0336035c6798c6d19f6323469d87a30f5623ac35d82491a5a34dc15787db0d9a218c51c42af99c211e462e82ae9a37159c3cd80c9001600343d18d3b1a7216bc37f8d2d0f4a340c6a1819b07591ad63ac86b49a3320dc41d470799061c1c6404bef811a16dc5aec22d14d9220e5ae82f502b20c84266888281df03bc2e9442192261082456c3a5115a054a22cc3470a7a1162315c5cb0c5522ce3368881118921763ed885f10b91f4e6828d0719461f4c550454f95a2153c45947838c022fba3a6cbdf0e9a2bdc3c144c9811a02e2027c4f3009d104e2648557082513ce568835f09e520561118313102a18ea68bc02705e52e2e0e681bf03962b343af8aa3161d1f76171818f02aa2e2a33dc9b90cf500f6179803d0fb9345620686fe93e72b1c04684af05ca27ca624c2f50c252ce60b68b3196723122480c60516610e165688b4312e1084e30282128613156c3388901070907ee3678cd10a15060e2ac84a3053205640fd81610612060a689cbf3159d344670783ed0f6d18462e68610836b06d40e7464b82b2192a08ec121009604721f8c3f107dd1bde2628ad106c61bda1c2c4bb0709343e0908883807e03f23b5cbf3159d0896112876a907f220c53e883e9a1b061c16c46098c122b3a5d7c11f175d24c63b18930907f20fc49d4389808a14f42548389028d0b4e0ca82d29a172a045664d09803a10f2681ccf30e0233ba680c8eb17e930061718c0099ff17fc4cc4cfd937a288233ac7ef0ce9234600c8021011500ce019805b03a51916468870a8b1727a432245038132140c13e423f910a175c2c5823e99f30e040d2402f802e004456984df0971009e01780268a431514290863499e3017419047af925e1c620c2c4e103091eb63d687af15ee386a4feccf10452088c540473d93fa1cf2648c4c501420d746484cf7881a11e22f5c5eb0bee2b7267ac37707952a063af875687532a041d44cf184522b32677ccfb0bc933b64428a2909ae2b42675cac7008a12bc6388aae994f250c4d48ca699d317545684ce787aa28a2672c917082e16aa15ec8b90579338e0d381a90a5e1db2555c08f1555337e181831115b93376568854d1635336e2ad8b1a99b324f44fb883e9167193c179416795a215640b342018392221c4a289b90401228e45988a30821335e52a8bf295bf353c6b24a0380ba24ba4fec9fd14062b7a66ac62718b5223643d888d15bd04fe1b185cb177e04fa5dacad1158e2b3406780cb15a616dc56984070b4902ce51e80b2966b23445da467b910e19ea533cad100c22b1a09fc4e1106e04fc013c02707ad0e3626d8b430722009c1c643df87be0f642ad8cca90eb341468387cf0faa2b7a235ca551669081e2358a67040d11a625a84691609217643a885c8ad313942b44cd389762bfa668cad100c22b1a667c9a912262662666c4c315b9332e1c08bf2999315dc569487990be21e2553caa715a102ce022854501652a9e0308ac694f701340ff81f8926f02a453d87350a8a20d2436caa7015102ce0598c888a3724dc51c416582ca21b20bec8850a3605f262cc4a30ab231644e34cc789460d641ee4b458046007c0ac8833168933162ad8a26997f0f9465f4c898a8a01141da4b958ab60f82517ca4f146a28ba577c997172a2652220c7750b5e1102523ca4715a504fe09f802f05e521e643c839a9493135c64441238246141c2868a48908322043668aee852f341c6828d571ab20a5c420866a808714f41c0804299870c84419803f156d08c61188ad085270a5c1494cc1959a1d7c3ab4cbf868e0eea65ecacd04461d7c3ab4a1f8baa287a0f1c03d03c62abc0e94cbb9256265a4b5c233128625ac1914cb995a2153426b8754961f21f458745778b9615da65bc2e3106920fe1d28152852720fc0018293064132d606f83b899671d2437f419b819e00ec0cd4339959a1f6c19c464b8442174a0b9c06502ae192c0b94afd95fa2fe47078dfb12d9171e35689b910fe1b343784339959a1d4c35741a38bf2171a0bbc1b303461b6c2e3417382ee05ca177c2ef067132c656681930b21291e4e68a46995f061c5ee4cad831626da655c909181904ce4138132991314f41c08980924b023464447718daa1b4c4138771124a04ca523ca7f107911fe523847e99532b4c48988c28f8b14f40228146873f1f141cf4ca7927a023c07949c7938e0c8233ecacd15da19f2652c071117111fe23f8ace84031ab4100484f8da2213c2914c7b959a275c5918a228ca32b4c4e686509273175449c44a195a6135c2ff84a086370c6c02b81f891af07740e5815b11ae2b3a625c5cf08c12c9656883630f252ad610d82e5135d27d61b18c9e927f2b1c55a8b9c921b24fc1d283b483c700f452641df83be078c267890d127907de0fb81e30f911d8617f866d11610b361668d0501920dc46708b251a0d))) (q (ReplayFast.packedGroup 6 0x8740b241838cd2231204dc18319a2026c0c1813d15a6013c6fd8235105e18045698ad102d62b3c3af8a3d19cd060e20681830dfe218c3a2852a830710343cd80c91ada060c3ed875f0d5d026e206879b019233cc67d8c8d013635b40c187db1501026e206879b019233cc67d8c8d013604f40278dfb19a2011417586cd048e1b340c48c6d110233442068cf3009e37ec2168b0103ee2f0c2d9847919c222bc3f287e30bba200440181f8848f0a6c61d89d91a861f6c48184a704b207743ac8bd510160c1444289a515a608d42e7824719c9096625389a50fb62b4c5398ce5132e187c4e989b3137e24443ae866d079a2f5442e88ef11d22194407880b04b21804515855b149e2b3c38f8ced16c109665698ad10b9608a42bb8c9d0b41091e2d0851f048e0b2c12c81d1076203ca0fcc65b06ee229417f4189827a2b4c366804f1bf6062414f8bf9122e1834568418981ae0bac3018699031e10920c1c09b04c504f60c18acd027a1d14390413d827a103437f413d99c20dc406481831ada013c6fd809b05422fd409e8189159a1b3c5c44189959a21f42ee891303122b343f3866315061b345e089a50e82203450b4183809e37ec0fc82d303060bac02282c5095e0a0c0ca853d0c52293413b804f1bf6034c54e4277849a2fa4440875f04ed0b4e6478ace83070b14141804f1bf607e40c18a0f11ba0e04126855b15a2033c0658b4310862c9427342c5809e37ec48989a50b5612a44d2891301aa011417586970c162b3a141c04f1bf607e4162804f050637ea162cc8f159d0a0e3028a99174d06863d181a084ef0e0429e8c09125a018c22c8b7c84c70a8409e8bf4849b0bac16941f9939a2b3a0f0cbf50541068668082a083071d245218a28827b34ec124404f827a33841b880c903c204f467083710192060c3d581f9027a060c2b387ab009e09340d0840d0dfd06866b6819505d606846b78ce106e2032414d8667081a3174225847919e6299c3d9424d809e060c2b38d6f14aa1d7c3b541f99a5a34e4475840d0dfd078613187ab049233841b880c91a76103437f41a19ade2b3c1578d6f1ada0b1415f8abb03f20bac1658acf0342180456980a1136e09343ed8ce9050601143148ce106e20324206877103c21bfc679829b08f216cc68387d50f9e0c6c5478a95122609da18dcd6d0c022d2a157c75f19ad09de268899483f32b3c6708371019231b41b386ff0536210440f81f90ca1068656786030c0a2b4c4e6886a830704f467083710192026c20686fe827b04f4064840d0f3504f6027800b04ee013c0c181a11a5a04f42b3831b1add068613185670f5635bc02b8d3b06722b4c0d0875319ae2b3a13bcd390f46159c3d58d6f1ada23ac157840d0f36340c42a851915a609dc56742af993635ba0d0c1a1055d0eb61b3879a867329544238ace8637218c2ef41a183420b943008cd1111d0abe6818a110ffe1e6a14dcd3b1a6e1aea13bc9cd0d3d04f60c18d2d009e026c09e82770e922954689427784360b9463d8c6d06ce1e6c6818807019e032c2a741839ada159c13183ad1a59013e0278d6d0ace060c005809b04c61e8c69c8d2d081a0ce437f4183819210343cd40579a8616bc56f404f8306013c1b880c904ee013c1b880c90536013c1b880c90016015c6968d390f461eac475840d188d0a6e6a182630b5e1eac6b28d4f1a761034623427798da0d9c623809b1a761eac47586bb049234b469b827719a207e213bc371019231b41b38c4701361eac69d88eb1a5a09243ed85c3159d07e63ed8c6d06ce1b3409e8a390ebe3174405885f100a21941bd844b0e0e11e46798b4517762b3c602860117e61cc452987a10e79015e0c180570fb6170c567405794e60b940c18cd1009e0dc4064840d188e026c69d87ab0d7634dc3af8b9d0d9a04f413b885d100a219440681f900ae2d1456784a309820f7c1b18ad083f333cc23c85b31a0a341c5e187d50d460cf44df86dd0d85060e0278371019235bc2b3809b081a311a027c2af19c20bac027838106fa0a6c670818319c207e4206879a83f30e0468187390e19060e0c181f91a76026c3d588eb027a34b20c1c18307020b3467987390e190a6e6b785670536026c113831b1ade159c157822701360bac67080c51a1a340c206879a863731b41b3879b1966340c0c3830d0a46139c0b2888518b62b3a027cce1081a1e6c064800b09e60c6c279804f00a6338218dcd031a761e8c3d5824911d634b43ed8ce110c61b3451c429b81920b343cd8cf306ce1bdc63642639a86002c2d787a483f30324206879a830734ec04d82490f55026e0058d3b0f45013e279809b081a1e6c064800b009e07e42798183013507e669685af1a721e8c3d58d651a9e350c3f985c3159d060e5078ce081372b4c027c4f319c210343cd80c900160abc131879b191a0c34668818705d608d416d85ed0bf2338456885cd0ab205ac0278623030631b404d877f0ef631740418c83190204ec09c836307aa318c27c409b95a20614668885519c21d4c02287810d9a28e428d87ef00020ddc373803c809f2b440c2816b0ab217345718a1b097e306c051829b18b2131c0fc8ad102d6026c41b804e83f318c433884fb03f20d6441942639a761e8c3d588eb049204f469641c78b62098a0c1c16b0ab2338402b831b038e282c0c18a6b1065) (q (ReplayFast.packedGroup 6 0x39a06ac375159a086c06a889b0e19035642f8ad3159e170c5b98375159a0bac0c38237008a273448980d513520c3412c833d0c6a28fc2a280b3149a1094657814103ce07a41f848a3897e092244dc52d119d223e4e68c5a90f314841d9400995260022437c3a5159e1ca453f8c5490c71124205485f8e1a0dd456682eb030e066c18684e9019620dc568485d93722e1242ac4c501420472428c6651622296a33fc91110ed1666290859885b3031416c46739212304a148cf130ce5059614881648caf19fc32b484b867a1b1c425479d8d96264a255cacf139e1e721dfc3e709560efa427ced711e104d65f88135157d212e33f8cd48c131b1c3044707910a1c1a32bc92b0cad1cb64d3886f0e59211e3a48cd686eb0dd4567481b840633ba409c6af0815202e02083eb0765201e73283ed171d020e10180828fcb3b7c3f242c999f60b223c6c78d1e11121e2438efa90072ab440947e5955a3bea3ecce6b1d011e9673487d88f4739a4740479f8f3e1e92005c00b0f451f863cf87a28f5f3cfc40d44499e7e112237dcf4110350cd67a083348d5f3d0422442b393260acc4ca42db85b62b4228fc0150a3d18ae2eb86fa8c23256c30845e58d5e2b3a1f8c9bd100d0fbe3f087e4840f0fc41f74201883a081a0ddc1bf038208020c0c1bb030105de0ce81768637077418d416182c22b322b6c56d15a5087e3158ad0810b087c042437b88960dea0cdc00d0335112e206844a8107020c2f2437586ea00f4405885502c11c7e2a283b68df316243eb46af9156281c38f440187ca1002354c6cd10fe226a310c9b90d510dd6366803d13720cf201ecad1007a1c3426b8ad30fce2214277435b957e04b4464430193fe1c741ba86f885b70c841ad87ae851f191c5fb878a831b3c0478180f70a26301201ec03d0e1a1ce20b2c28f094505863af8620807b200c569816102ca3344186823515a21c340b38c6109be00f20b2c6cd0d5d0586366880315a606344238ac705b605842c7841d083e05942044161908e200c5698ac70d9a21fc3ed8301061a33440c685cf15a21c340b3855906c605ac26f8a7b09fa0114204816112c6027c190816f08bd211e36686ae9087131c25d833c82c32b440b0815d09f920be3af8a5517e520a6175877883ff128c0ff832090072b1c38688850fce2da42c9859d1006342a40fc75f183d20466a5844b100a2f6a3b9c7731805203e3f38878851b35641468d56901b006400d834a90172b4c3f38a468df33c0478189ff13ba281437c4807898e31cc4c6480599423012401ccd1105d0b6e18682eb19a208d416d4801981e1dc23a6c74d1ca1199e67d86668ef7350c3bd47ff954e0b6a2efcbdb0bbd146e5ef851a8fef28f43138a288fcb29fc5d9477f986a1dfa1e1ce0307851dee5ed877a8b672f6c60744f39a6a16ca1e1c4f307851f1e1f688d48adb08842b647b39ade33446b647ad95a2172c41b87188f572b1c416883905e51e864d484a513391d662ad854d0eb11e6e4898a768f03350c2d78bfc8eff0fb459947118b5e1c423bdcd4b0ee316bc13346899a5a1a222dfc5c50b7e2b723b5c6c11cba3992310cacd0d9a1882099c13315a51d9e0448ca487eb15341fa47618ece28a2246c4c7091a264a3acc75f144d07fe0ff804d00dd130670184c088c711745a484628e83023c34246779c0a19da2d0c9171226168227ecad109f22d4427e445988b22f645808bc28e7b21445694731959a148c59187128e43062c29e884a8e3b3c045028f028d67172c359470b881a340c670449586c6175426284948acf33cc2b343c396660f0c57b8e168e0f316c56746ff89ea20dc59246f78d9a26b2204c19b05e5021604f840901091b7626384bb13391b162968b648d870f9c25a83e08d7f244c48b8cc88d7b26a425485aa8d6b2b1c1728aca881b10342f282c9164e33da357cacd0ebe188234fc3a507651a665e6820b17b11a2660782670b5d199e2f282028cc726cc4d1899e8ca32f64101463186fe334a315c4d906be25a2314cad10a9a2c6a05bcc95016e2a42312c21b1979188e545893c813b172c1b1809c8c3f172c4fd461192be1f1c34442398472184230dc75d18150fde56985cb0b190fd61b184c50c350fbe1f783f70bc10fbe1f783f488ff11fc124461b872218941794609936a24844c945df9a8616bc2d9cd4b04ad15de4898c0c86cf0d9c2f282c9164e30c22b3c3ad19f60b246818ce1186111e62258bdb0e0233820d0c79f0341078623c847f0f4609240f0451f80220e94304812b127618cc2d24083875a020a1e1ce330785146e7198b5e858738cc161451996aa1eb2279cb551c39123e24787ac8983123c70e436d9ac60db2166c2cd1a7112fe1668d3a80170b3400540c9819234e223fc0c91a7511e6064800a86f70dec35f445986f61c2a225c37b1a6d103620686bc888310343cd436786ce1af221ac8a305fd10b630288a70e7d10960c38cc287ab186c2204207802a34620d9cc01159906060d9820682ef06040bb43cd8382235a1d8cb0f15990ce6362876086371fdc38e43058d6a2b32169c62b15a1084e1c982128597028454442c592022b3214fc01f11a10a6e51e8c888507324c56942778952333a131c47f159d0966111884e83370e0c0cd424794be2b4a10ecb17158d07e621a8ad283131a9c3f8882882cb) (ReplayFast.packedGroup 6 0x20dc4608b2504ea287232bcb8f00950dee56989fd15a200bc1bd80cb019e139c41b8bb886f727f432b41f7884a07dc1bd44439c92320c640818d042e04dc33084428caf06cc174c41f05d119262a289a9125a078a306ca3d0e761dba25cc0c5061e32445b74479897200bc0c98be488873a1c3db877f088511ae5ba892b1352229a221c58911a6270a156cb8f073d094646987ec80df01bc2538acf15161ca451f8251037612ac596425193be01e45678eed15a201bc2538a3f0e52030c5458cf318da16cc2b3888707da11bc3a487011c9235bc5698e871cba172c1b18ed7095624ac32b8945165a0944443874914aa110c23588110c9209ac2f28a4a84a3196c0fe8e0f1bf631744828251009e17643db87cd0b2a202437d840b0d5e24845e78b3711a62ccc4b68bf508f2205c3e48777055a17944cf87b484a3277435182510dea26fc180439f9d0e1be45f389c280df277c3a4806f12122b3c25389b90f3a3352090c12113ed01be4ef874915a62b3c568809d06c6324430689d70b1e129c66a8bf3064a156c3c982f2809739747248962808301041f5804b024201bc443839e88ef39747248e870efe23e42c48477138716544e14649910a192456744779cba392446987a308ee1982316c62d162927de02083eb17f50e5e4438ad7072d277e569872d15a1267e4428500900f39241e188f91c92201c3d1497b966e1e244cf485381aa33cc40b8852914f049c07a444b88f2112c65088a691cf0ea462e880482af055c67848a791c230120fbc1f71785141646d8505113d214e453897b167d11666798c310c8a07dc22c4805900a238459f4811937a30e2234c36308d11aae568854d0d551f663688c988ed72f9c3b587d887a71b441e94651902e1942131cacf14fe239c418826310a51f7e48987de900b31b41b388108ca331b45ec88050ca1229676b88f0801712fc0054771903612fa2d9c667097d10962d98770866308a4572427f966e09fa18ece0f1cba37ec2d78d4304ce2eb472e8a370662109418e484f91a6229213fc653109d05960b2827e933f28dc4cf49d991a6270e40487ed966e1fb2452c595166e218a3f6cbcf0df62484357840a8e9b1fb456946778cee1d3235dc8a5171d0b0e35d8bb70585218e5e7880310c526de27a86a492df21d44b78ae090c71ebc490886287ab23c41488448807b00f447c41a38aae068a01ec1971a86020c3bd83d51ade00f467948b5910222d442b49a3813212044fa41a38622068a4b9cb25096d106e2a483e907c1096619888f108360a443c5825912e5267e5e788f11e0e23a24c6c95f12b624745e8498393920f8a147ceed15a223c44748f07051e1e32474c819052223a2026c559009923a62ba85b90815106e47482910b72106c2ba8ed70f1925ce2dc8575083519e67838678924f234c59b8926909f2ffc40c86fb08161abc427829092c716242ca8812927334b4113404d809a0fc2409ce6512721f6400d801f166e2fc45e78803066a248440949399cca1f6459b8bcf10321bec20586af12420a4407b8beb11e1249e5e789210d5d234673287d9166e2f3c0f486fb08361abc490829111922344478481b8882206c06a46678ace0eb433342919e1a0a4233ccf0d0cf10cd6785833492433c2c14848e99dc23bd23c7cedf0f1d15d678985748df73c4c37d47af9e261eba2dccf130b711e9662087a485870b0c3d245898b121e923ebcc410fad1aee16187d68897112c35d447997b61aea023c047158d089e23c82268d1311e434448d793ee23a20bbc5f902ed1cb630088d687230e44568452b8a562b32383c4d70e0d1aa63548acc8ca31944322400993860022237ca410e5908060088200830311bc0c0431b83960c6a23cc08308f1246e301833c82ef0c640bb472794a61c9a33ac9d10e6619d23e5ca8b0f95147e179851f17d924665688363098a156c280890d16062cf4497804b07bd24365688b03150d235e26b88d687eb2b4426b809d1922153459283f48c4722a431146419a0a341c107864092072b4c53c8a8d0e35240651a8a4f146523be5a188d691d3243449e4095812a2d4a3f6c91b0fd9020e04180d491bb0d8c25d893891af0e044c148d582c613e431f85638a1a337a159c2b30ac5234647a8a36919f2f1c16d44719cba11c446948b9939a323a344c68904051c9656988b90e4923162ea854d06c601745eb48b997361c5a36cca7d0db122be1b1805c914f112c6a548a58ef623e2139c27104e6116a1cbc919099d0e462ea8397072205a41c2489b95a20d8c2ac84f88ec327443b0485f95a205ac598483d80a63382406c019004221a458c828085bb0b74566480186aa0bca3b3cb0106f51cae1af837d07b91c2e171818703b11a96663832085e3175410d830d02d60a245f14285850a0bc2295c75f0a5511de732880d171d0f6623b8acc8287050c1ec46998d4a15c2341c91f1372267a243c3570bc5109669688f512ce0a3434c437584361a0a12ccf071ce239cc47a89731191036e7708486810b069c50a80db010908de52a89cd147e157a113c771100225ec1bd41e99dda206206ac4410e1501e642f8ad306ea2b3456780d500f2035442f8ad3159e273453f8375159a0c34175818716e628641ca883d0e56089c2eb809916b101e64898a2d04362cac2d580990bae26a43b388b900f2))))) (q (q (q (ReplayFast.packedGroup 6 0x31b435e8567186202cc4518c5d17ea20144b683a911f2146c1618595049239245c781f71cca2cdc4318bcf1e023c0c07b81e90a2622ec3d78a3707aa102a124c43b085610cc07984650da2210a11cc04505d62b440058acf14fe273429e8195122613bc3be81f90446175c5d386bd0b560d8c35b83a515d202dc2f7892d01961b4406788ef067a0aec28141fd8a662aba0fbce5d11a61e8c47a89671cca082c35d403d801600f41758045159e26e45c9891f09e22a0c523892917461efc4548b711296329a01ec00b095e2b3c52389cd0fd607dc02282eb00162b3c4e6891f070214f40ca8b93137216ac5b8826314d221bc01e41f78c6a15140598a3f068e0d1402282eb172626e44d68b710f3212b46388aed189e2f72061cad111e618a40b18c5e81370c0434c89dc808f023c023406192a23972028c6a1074a08ca025c601119a030450a403d85d629346758ab6801700f40058ad100c2177201ec00b19362b4456980790096070436681dd116a1cb46708cf318ba33dc06a87e303ee156c707809b07da1edc776875f067a131c4dc836311be0fc45678ed701861c8c306805111461e5c6fd8c6d1a0e00f2025c00b19362b4456981fd0e5a0bac67081f70ab6383c04d83ed0f6e3344366807919e60cf426389b906c60fc446f8acf1dae014463685670b6630c4569855b06c6237c0bb8c6d19c231742258c5d18da0d8c0228ce10ab60fb47078eed15a6173402584a704ea0c9401489d312f219243b7404b9a8620140258dfb06d62694672890c82ef0e0c37f405195a22b4c396830f19220284028817704720bca0fec07903ee294c2ad800b1936334444086cd15a62b442e6875f08de1c1c19e84c7137226cc0d1836311822f1c59283f111be05b433884f50f76243430786c3083615ac25b8ce509460cdc01d89a905c224b20fbc00b15a21d7c569872d159e2fca025ce491d0e397401e8ca311da1f4c14b866104ae1f344b685951666276201ece5d1c923a1c2ef896d166616240258595171e094401e41e192120fea0e8c995135224b42f7417780160abc06b80c50ebe0114175887d0fb62b4c04e85cb02ee20dc0fb89191182140448b841d096e029c576877903c2215c40f81d10a86048c30e89a9132907de005875f17e5078636a86d30edd06de02282eb031e064c5bf400b80162ed40db410784ce1d9c08341b78bba002a083c1f704cd040e5268bdd00c62aa2005c079159e040c00581fd137224246068c5d01aa2a2c6a18d6f19e60bac02281b713be2b3c0818106836f338467b83a90ef620146828d071942238447680c5173e19ac25184cf14461a546538607036e1a7a083c74918b626e4484879d139e212a081cd6f001601e46798ad3020631b42b381fd1a86041c6708c3107523174402410780f235bc4ef800b159e07f4569810305260fb463683ad0ace078467985b304922fd46888e0f1cba39247438701020e1dec5688eed1bf625b459985891dae16541288c5d102d094672e8e87190632040c681370e0620243308250852731b42b38d4319e6211c6708c3111cd07f60fe86c1159e2b4c00582351a8639244ef8d6f1d0e01e467989b918ba32ac22080d50ee237ec12481e117ea14641e186f904fa383c1f688f9171e2f9c76b8ad11dda0e7c13f8f011e061f4c0c68a37140e14443c482930f0a2f34150890913721e745458729147e12ac42542a199c21dd463680c5061e0284262811d0c7909f6484882519ae1d6c28b42558c122baa0feced71ade01e456989df00162b3c0818c6d075a159c0f08cf30b6609245fa85190b9e397411a8d431c923a1c0fe8ce104aa383c1f6877f15a23bb40d1836300962e3c62e88f9179637ec4d2836b191e18342d785ab19ca273c4e889310d962f342d085c11976110c42187750bda250403a864108e6082a12ac9df159e011417589bd19ae1f6419e87650ec61d6c36389790ede26a43bc825501e507f67248847020e3bb47078dfb07da1dfc47c8656820f196c3064103818a173c11a830f01422ca426284b904fa047420f862c80df0c3c42a400b93be35bc569807900de33841758045159e2a2c06182c70e4e242444384a718ba040c63681bb165a189c21a800115a222a400585cd020e33cc4b0895b12be2b846198705141a18d2083cca7112a032c36880cf09ce1a5441b8aed10ba21b4512400b959e0b1c03c89df15a601bc0818eed1ade33cc670837119ee0b2400584bf18ba31b42258bf505420bac02280c308d6383c48483ed0d5a26e436087271c9214643bf81fd0da20f4c3398571134e37ec1808ed7020d07f616389df15a62b3c08182eb008a129c0dd8b2d15160dea083c8f90559040e1758045018611ac48484a7018a07f443b83650a460414081810709d21d945f983df0ab62cf41eb45238d0e03d44d487ca83fb1ab44dc888701862dd44958945165a26a40fe88a688d71ab44dc8887121219bc412881d08d50dee48488771152253465342c793be2b3c061806f15a6129c1bd86a315a2172c2f685f9165e129c06180450392000448889cf115218343b789790a8a26a429182c715f2139a291c54515160bac65380f5125a03cc059852301022bb2291cad10a461dcc526827104de018c1088aaf064227d41e78c508d4724ac5968379064a2fcc42182758ab62b441b185cb11be) (q (ReplayFast.packedGroup 6 0x1774443800509761e741148b8302e226a4127897906561d6c39983cd0f761e540eb81cf00520eac5f042a7898e15da0b8c4a3158e01141908171077619f40a582a6856f2b1c36880cb019e09dc3d6814b07750ab61148ac705ea2b4458181e50b26301a077c4c50976131c1178ad1158e03ec1b18a6114c62a545478b830bae334443f86cd0dbe2664396804504ee2b3c3af8a39145e0ad441c86ef0ce210bc07786a4845f2e0c68541e5845e2b1c0408b030b0202e2020cb8300821aa2077c837160501065308acf147e18d42eb8ad106c601042cd8bab01f62b3c2518381083e107450a854d082e2b1c17280ef0bae2b441b180410b362eac07d8acf09460e042a68417046e183c366833c81df079411b86d10c1e0cf205dc0bb01dd01061568a97166232e405a80fb09460e0432e8ac70452175c5688acf02da15343a4804105ca0d8c5318a95151e08dc2b78a030ce2210c36e86d1134e268439882d5062615ac3dd42b38c1e2882156c74914c22b3c62d42a78b261d52150c0cb09e901063a98a6100820e043d38ace80832b3c5a382a101f62b4454b836314c62a545478b830bae153459884d7178e05b4251805310fa0104263839b0d9a13ec43087bb0f861a4a020cad106c62b1c22d8a8705b6028c0208840854329cc56340fb95a22a5c1b18a63158e175c13e808705ea0a9c20b841d0b3e107c2c18a6d00ee2c1c58982f308c600e407d86d105410a9e17a836300ea1b5c3a582a10da22c42150c4c7010e26644d48ada84732f3c11c42978bea154c2e44239866a23c411c4293924e102a11cc67904710a4618f844e84fb002c0b0426388e2077a128c7cd109d091e37c8be70b2a2cdc4048bcf0df6248411cc6af081508d643a8639134219320efce5d100d05961838a588017002c0b281df0c062b4c302836f159d06de02c83e283032f2c1f68b8e82cb002c0ef860315a6244c0b284e3159d01b6240845d00e201b407e4165836e1d8c3a482eb001612a406980450d2e077c3018ad315a22b3c4e68b2b0e7a1d342ea8ba3115212ec0b2895708a905960c086231346180c569874904462dec1bf8ad10bfa17cc30281650a8a30f20dbc1b703be002c301804505d62b4c2548ad10c0a034c56789cd0e7a1a342ea8223125a12ec568836306fe17f42f9823507e6059211acad108361b0c318805d11aa0c820b2c3b70946058c52682b702c906de00581df0c0618140db8ace83032b441b1800b09760dfc0ef860315a6181456786e1083627342548045197e100c17585fd0be611a403d85d5160a0d4418181810472156c11a8545146108d602283c1046a2f7211ccad10baa106c543805d02c613e431f82c102b908d61a28aec842313343a041df83be29cc00541f9865e128c57983b7074a151415341df95a6077c4898247159d077e00585911962063c1c7800b01a60dfc254873e836f2b4c4474123846a134a08ec449114a0a4204ec08f0d0901fe1c9842c807b294464885970e1d002e00589130d7a002c01e86cd0ebe203c3f389f910ca2b3c4898a8312460bac022809d139a28bc091811d15a22ef42e18c9b174e283c668869719a20bac022892d15a20d8c3af89cd145e244c10d81b705d60114079892d15a2109c256843b08d20f2c0bb807e836f06dc53a83f30a42294c361807f074a329c49d82df09a106de02282eb15a20d8c3ac82391086128c46f817707c1048e48982b2823b07844d0855c813b2b443f3872d0b862b3a03cc92d155d00f6005803d12261af201ec079007a2b4408e809d09710476567804505d601e4062811d15a200f400583ef046a173418788c709d217e42f6859318fe03d44968765188a048c1908bf306b2336a09ecc7f125a2bd2081cad102c627540db83f881cf2b441b18973121901fe56881a306c601144f883bb14ae0ed41f284a30a86058c31f856309f901e600581f9023a2b3c53f803d00fe04740058079159e22e46fd813d1ade33cc63685b303f233846188567122616ac62e844b17ea123c35e89cd0c6a02cc1d289a1146a28ec02282eb14fe3b5c1f68eed1d0e002436083ef04fa040c4d68d431c1e3924368880512da1a5c653892d07522ccc0ef895f12ba25bc46488f90df2276c5c7859507162f9c3c2897a80ff2b441b185cb12262b3c4e686350a8a1af402282eb117201fc48982eb159e1af44e6863501662b442e5804506c609241be838301ce032c27388371771039e56881a3046a2b3c35e89cd0c6a02cc1d28545008a0bac65380f5125a039c568855b107205da073cbf30eca21cc3bc8bdd149a07942f685930152018c1088b0918960f3c3aa407f876e08e42518099125a1b4419e815100fe0244073423995a2058c526876517e6156c27e80bb036f037c0e7410380162b3c01e8ad1023a07e44d681030da206da081c4af008a0bac4e689ad0c6a1b443cc8545016624b408141f9823a002c5678749111d07de67e89bd01b21e741b4411d95a21cb401ec00b159e273476b803d1cba35bc09e8e8700f233cc5688eed05d608e437088b91c1e37ec1f687b7122613bc3be81f90446175c0fb80c5098a125459482cb061e0284724811d13ea266c05280d50f9a2fc4451859510c62fd439741f7939a18d451f8ce1122607e42eb877d1a861b841f6813d1c1e1edc1b188b91bf6011472e8e8719e6) (ReplayFast.packedGroup 6 0x39240f783ed1666383c0288a3d036e2e6476b87d304de3a1c00588ed11c217646508d0501521d940c781b115da289c27a855b15a23bb41af82470566128c55a40a984de07bc1f68e0f00a228f40db8e4916661c042a2804505c620a441684f501520e9445586a107ca18e2054c915037e072c74388ed11c217647248b991dae1f4c6838d050f9e1f546508eed048e29f419d80a90646280415889e3194e08ec2688b7105da1e6a076c0ed1c9207bc7078051147a06dc51d8b990fa609bc7438229001623b447085d905c634143b2818f032606c45768a2709ea294c5688eed106e0d7c123891314fa107419f8355074a082c11a808712d62ddc044826481db20a441684f504de3a1c2ec8be7166e392476b8ad11dda091c5e7891314fa24842dc840b0aea3c1c4788a371cca39741b184cf11ae08ac00080ed06f23312076cad1002208043d683a501da02a2115c26f05c6139c65389330b5507be13781ef0396073416d41ef959e09bc380805103de244400081c9045601143ec82bb0ede189c43b8545112623dc31c899d1352051c1c187aa84570144175826f0fb2341c68287cf0faa24545fc89b105aa177411589bb159e2a1442d42eb83de07245678a3d0edd07be52a837917e62b3a028c701032a002c17188ed1942328c29e804503de0e0432a8acf15a21cb42a68ad3139a29f4489821b066a014441888bd0f8a17bc1d2863916f2021c30a843901da0ac4653897d0196139c5a1833680a30e044898701032a0b8c5678a7d0a7a273402286550016328465182eb066a2b3c53e8381008a14f46838d0500420f9420080510cd50bae31c8b79065610e42de85bb077e0baa19bc10f16350cd61c089130e0206545678a7d0a7a2734022865511c223b44d484af06560c8c31c83e500a10cae56788ab153e1852028c913163a014207dc07701f50c6e65f834707ca21e2175c2e31a0e341410a864119be17ec3ff868085c32b1c568812f00e2337c25942db937a24ac19e42d9923e2b4a16ac9a513390b4e17282d8858f12d466642c195a61c6c38a82230bae000c4064025845209bc0128ac705821b84568802f193608a45768be509c22ee2160c195158e0b94114826f0fb2326c1684025958e08a413782e5004a0b0443982c71936338c16842c785ca26d42a389cd181a08dc2c289a90a7e01140ca8a4d170e17ba160c26f136a1b444c94025804a08a44398cd685771d9466b42b78fe6248a156cc6d0ca10a9e52682b90c6d01262a2804885072474308839684df29cc563404199e6338461885671a5a16bc020425194e62b1a127c04510722bb2117c7a90c6629f42d4411d8b5e350c69683ad0192015c08e42258026003c5688b430a9a2c920fbcad30fe6000c489872483df14f457c41718a8a2b1c5a38045184102f605e85d2800705c45c1800305062b3a0f2c545147a012651f8045009106de6fd83ed009e1eda0dac26f093505fe599825082e32734567415d80e61d3a0a7c0c5175d04761b384f282272ffc40c87af023a102a085c021003a3b5c5f88862820f1e8407940fb89ce03f2077c15d03b202c427c40d9865a04bc1ad40ab87322b0a053c155117e03f2032c2f50a8a011441a4063896224b4379404199c2041a012c0d30fb1000e56880030ab61534012817f159d00960128a6115a2000c2a685570a92156c563804105ea03ec1b18a63008a1d645138a31159a1d942a2822914e62be45268bdd0946018c4d485aa80c70ecc1db8113070613d45f284e7096e02042f680fd120e018c085847c80930edc2518159149a06d4132402595a2000c2a6855b158e298453183cf078e00940bf8ace804b011451884830e3d000e0208a6114c6000c012848d09061b443668acd158e01141c1837d10722bb403282f2804b175c5688a9706c62b1c13e80410006009417a8a6114c6029c01f80ab158e00fc17a8ad106c6164c27084df01b202045df849f0091036656884e109e902ae27b80ab01022efc1bf8048815713d40558064814f000c56382f501f62b4454b836314c2298c2eb80a709c213d40228081177e1af407940a7958e0bd4568836309ee0b6c567841f070213d405580a70ef218d2032c52115f101262d589a901e5009656382f515a22c0c0ac81e50b0216742e98837006202f401281d88007010407d8a9714c2175c117800300920166563827d04520bd4568836300b22b4439680d880b3271c58181e509be1604576814e80932b441b1805d0e5a0362014c065036d000e26384bb0aee2b1c0208029007e006c54b84bb098e08bc56882f501f629745308a630e5a128c0fb8ac90ce21f7402c8049110e000c4d48277095e1b4434286b501dd000e00d84a3007e000c26284c705ea27c41db83a503f2151439a80f501e21b443d4854b0dd503be047851e805312ec563827d045e08a456880fb06c6298c2eb80ef055a0a9c0148045179211d441c8170805303ec2eb8ad106c62b1c13e822f01de0ab419084c70452011425186a5056e00a42e889eb03de164c169402995a20d8c11784c701f6175c563827d01de0ab4190804509460adc56780050976298c262879d110e13ec014800d002a107c11286b51072028c4d486ed12f22e343ad831a80532b441b1822f098e03ec2eb8ac704fa010407782ad0642011425182b7098a298c52e82f509f6))) (q (ReplayFast.packedGroup 6 0x64456981bf0fce0bd40028c97011e010c0ac8223050e174c3198cd9065e1ff40a488810d9a22b441f897f0c5e08243788565104e09e41558742800b010c563819115a606fc17a87fd0ff6052442086cd011612ec053800507122b3c1ab89a50c161b6458e866308f62c142428497008e2cac19c82df10b225d44bb84cb0539029e0c88ad3037e2b1c021808b0726029c4d281d50976026456786d9090227d456841d586420e4c0a4884109762b440e2c54d115d029e56987e709760bd411181530a7a12a402283a517a60edc2f78b79013218cc053832518ce2b42053cad30fce088c5058155159e106425d82f50ffa159441380010e36225c17988bf0bae243c65383c500d9022e563819115a606fc3f382f50446052444086cd1372314c31786f10aca14f42548045000217bc0438a0b0262029a021cac703222b4c0df87e705ea088c30c81c518a6054c1c48043011507160c88ad3037e2b1c3f3822305ea18640a48841072612ec20188c515a1022e21c808a837f06445698913032220ac5674149832206fc00bcac70832005c568864f0545005e56382f5018e2b4c1c981c51226005c3f981d5011e02340a48ac7115a2b3a0a4c93b104226a44118389008a018c56885d51749005e20a80170022106405084bd018e2b4c38a871715a222142eb8003143e0d8441d8c6b174a25441d281490866084449e41d59226000456382f5018e0e4c3fd87fd192e1594551889903aa0bd405084bd018e129468784dd11c60c841a18353047e2d3a0eac1d50952343a0eac913158e0bd425e80c703aa244c20a8ac707122b3c1a989a50cb21b645ad864312922c120eac321159e238c456848101d9071656380a1097a031c1c98223082a005c008841905ea2b4c4898c650e2e22145688a1f107625441d287a9172d06fe0c88ad314fa2b3a0c8c5ff0322292456841b1872617fc1998ac6832306c45638419112e3244563827d044206440cc85ff083213943b68897000209bc64587570aca19b43fe87fb110226ac36685cf159e15a44568ae70842105c17a862f0dea25fc34889b30552122449d89c5046622c404c83a718fa184c10b869b06420ca438441b1958e08840c881990bfe1064272876d0726225c0008c8b082e09bc0c7889113721d5c3178564831f12a4563418b8a760bda07dc0fb158e10642a7411385ea062c30b81d481f70e5456340ed808a329a06bc019003e00845bc407985ca0be2032ca7d00060ada028c55519f100d651f8064802b3bb4089401399e62222006cac7159e0034569805106de004c25480d3139a18d4022854505c63414650837f00f1004e028800d15a6273431a8a3b008a0dbc6fd87d3164e002c69682cd11da23842ec82e31a0e34143e787d51d0e244c5168b2b1a86015c2eb85af002a26a44d0855d103639743708ad11dda232c707825707da02cc1b181b712da3b5c1248012802b003456989130b55004e724817e801b2b3c01a8013002a00340408b56815316d42d882c6806b3b5c0e2804503de383c114800b05c62e6451e8dfb01522b443808545008a28f4115882d09ea19541378b27001634b416682e319c200d4380804504de2c9c0058d2d059a0b8c67083710022080411a8bf511d633dc164403585e60c9401a8d1518da23ac08e8bf51ade08d433a8376815325b4054808d095e2fbc2db80b306360d1407d820a81533414054818f032606c457684f515a220dc10740a980a228f46fd81ef1c1e39241f680a9171e23e41378e871dae06dc47688e10bb22ccc3eb85950fa63bb440480d71226242437d8e5d0525035e101800b04de2b443808545008a20b427a8a3d05c60854101800b04de07bc56887010a8a011441684f5147a0b8c6508ca3039606fc07680c5173a035c1058af505e60d0467a421581da07bc27a80511732328465180c501ae0bcc0008379144e156c5cf8af4838b2b440e2818f02aa28920e2c0510c6a2b444e884f5038a13d4028863515a2274413789a5042a004410085aa842b0bcc19289d2838b071410a8377064a0804179421580a218d456889d1139e01140f7826f164e002c69682cd1942328c40d88eb17ea35bc3d9875f15462fcc4ca833d0ab626a42638b87138d07160f784f500a2080c31a8eed15a2273444287d307da0114707826f1d0e002c47688e10bb20b8c6838d05042a37ec0db896d044e00441b982011c922ccc3eb82470b2a2e3c40488f90df6102c3578921179e2cdc4698e5d096e2f8410785a5185a133c1d281c50c66094c2fc80ed128630a45bb422783de383c0db8dfb09ea014431a8eed13a227343e98701008a09bc0058d2d05c6338447088ed164e32846838d0509ce2bb41798ac1064a00d4338876f06ee31b43638c050b5630c462e85dd067a26a44dc8b8701ea11dc33586fd044e1a743458d6f10921bd211acca11a0a35bc3d9807913521b344ca422b9a0a063c0c981b115da13d45688837041f0d7c114800b05c6083c6838d05042a172c25b83550416021c19882650b6a16c403980a5058e119a100c8370452083c6838d05042a244c48b890906aa082c2d285c10d6616d416340ed98ba1c046508d0518da16ac02089a90f6601e2054c26f1d0e3b5c0f783ed1c1e014451e81b711da23842ec8e4916661f5c2ca8b990e0215143e9804519462f9c59b880301da) (q (ReplayFast.packedGroup 6 0x19456686350a8a06645638045076e0fac51f87d104a206ec3ce84c70b960d8c25b807500b101a656387d105ca139c127892d03c61eaa016c08b1ada2b340cc80a700922b3c4e68a7d182a392476b80a3158e0bd4022802d06fe31740708913005a022c566837f158e01140cc8ad1030a13d436686f7107201a4246809281c31d7c4358bf315a2156c05686b9010205da056ceed1d0e37ec6968b4719c20dc4064805717ea16bc6a1840d1196099c1e183ed1c1e23e45c7876b166e2f3c563804f091e1304161859515a233cc63686f701a239746518ca113360752049c06b0c3d00b6053802d0a8a2b3c4e68634805b2b1c56789cd14fa305402280a3011608840cc8913076e024c368802d00d602040668c49024a15e40df402d959e29f44e68ac7182a01140cc83b5074a185462b80a305ea0884016815515f202b44d781cf0dca2c24552402d81261b445678a7d014e27345638c15008a06641da83a50bce315c1db81470146022c110891307d604942f085790b0600b456789cd14fa30540cc8ac7008a0edc05183b5012604942c08579074a315c17a80c7092622fc000810f01c2028c56789cd14fa30540cc8ac7008a0edc09285830af2024c368808b159a021c03a8cc10aca2b6c09888b281c3040c251402d837e2b1c17a8159149a073c01a802d035602c40d68a6f01c603820dfcacd13261bdc56884c70f71024e5678a7d014e27345638c15008a06641da83a50c2a179c1db80a301162b3409285790b020fac563804505ea24b42518b0902e202c4479408b83322b3c4e68a7d182a2b1c0df81c5008a07dc2a28cd110721f4427a8147076e0fac56880a304420714563808b0af206fc0fb8545008a0b940cc82a701262e1c19041f7837e1d7c56780a7139a28a20e2c1bf014e2b3c5a341bf837e2b4404941bf814e2b1c56789cd008a06640df852106fa0e0c31a8a3f049e1eaa0dfc0a3159e273453e8c15037e2b1c022819903ee2b1c0228af314ae0ed41f381250a8607120fbc3b7074a30fa0dfcac707ce0fa4092857f0b6a06fa049cac7019e032c41b8acf0da2173413780a3044206644e68a7d182a244c0228bb909ce13d420e809306be0d541d285e70a8a0edc1f583e707d204942da85b119be18dc2f184a3161a01c40438b77133103461f68e0f1bf634b41d680c900ae2fd44b68b330b5e350c1b388cb04ce23e45c7876b166e2f3c56381b70586165461881b111e223a478380d10f1907be18685d083ab31b41f68e0f1bf62b1c67985671196099c47c8b8f1cca28dc47888e91e0e1e3407b818d0f160ab421f41c58afe06fe2d88cdf09d906c61f68e0f1bf616bc13388f9171e34b43c0831d0f0a1b0461241999352244c56384a90b5502e6563818705a501260518acf139a29f4563891304b6056c60a8ba1095e088417a85b7053e02e40468b5d03322de40d883a5085610cc32f804909ea0dfc4d6809f0b9e117a0d8cac7095e2b3c4f880b306fe24d44ca4199958e12bc17a85b70172023400e843c8173028c563808d0b6e02e411041918172310a0c7cbf30ab60fc20a9c4a910a1052600c801d0a4d036e40180db0f1e248478385b90aea102a053c0a715a104ce4118b670d41049611083eb07ca022a07dc4a31591037606582e881a3063417e40c390fa142a053c381000a1cb456689130a9a173426b865d19361b34524819913261bdc26380e6814709f456340478e620b3c0d384e680871b34566804304460b1436884a900fd010e021898f0d8e1b2c4618ace808709bc3668acc80731e2406e401795a232e459881c50b960d8c63b4005800a2b1c3644005800a011c56989cd159d0016563801704fa0e242548bd30072088c0238ad30fe631e43198ad10c9e17843fd8153074a03ec4408043000a028c1c985db04f605b40b183211416197c3af80a7032a030c45f8a130002186c09240a7802e14f456880a7008e2b4c01c87f3044600140518ac709522f4c1c485e104f6058c17a8393008a0edc4c0849d00c5030e17a853d095201141db838900c5029e5638017071212a45e98ad1008e2b4c01c87f30446001405185e104f6058c190808705ea011463480f280732b4400b8ac709522f4c13e853d0712011c44086cd00860e4c44e8039110a1c54319862518f100e643386051301005e0238ad3002e22043668043000a028c563803901a60344249814915a21d7c2958c670c9e1a0c00488bf186e000456789011206049415a88b280732b445678191008e2b4c5638aab05ea00e405384a501e5029e1c9818f008e28f40538325158e0bd45698043000a028c30588ad134a29f40fb821901da04cc4138ca90baa1c6c32f8223129e282c36e86e9018506460238ad30d9a00140518ac718a62d6c2638c66831f2b1c17a804715a62b3c555818f007212a4079418f95a6136426d88dd18a505263fd8304808f011c3278ad0808f011c5638149019a03445858497092622fc2ff84e50b46088c24483a5031e06442db835d0726001456382f50086028c2bc8b5908ce254c4a187a915b6208c64b817a832300bc568418f89ca16b20a4c5ff0726105c0c7873e814f066401b408b8bc20bd43258b78808f09bc6854017802e1284568401783622b3c53e80168087244c2508ad0800b06445698149037e1fec00289870c5e14a2002cacf158e) (ReplayFast.packedGroup 6 0x1aba0b8c17115a50766001823883af000c12341d580060e7a091c0030245071e001827e838b000c37d41bf8006204a0dec00311a106ee45c8ad2837308dc56941b1968e2b4a0d7c0030ad906b600183f6805f000c01741ab80062ed2084c10915a5067613b8ad28333000c250418f800633220bcc36f15a5056e12f8ad282a7000c120414f80061cda0a4c0030b8105060018c18827b000c5224129953a2b4a08ec0030b1904463708ad2821b2d3456940e9800603a2081c9e115a5038e5628ad281c326b456940db80062bea068c00315e1029e00188a08143000c2694093800615ca045c0030b5101a61d18ad280cb1ff4569404992262b4a01ec9cd15a500d600184d480632b1c13e84c504462b441b1875f157200c45638ad10ebe2ae41118ba5099a0d8c366891313c200d4563875f15722e9426680c702a500d60378851021a063c567403195a600d41bf8031055e2b3a01acad306c600d44d481e118ea339201acad301821d7c55c8ba5099a0d8c26280a1193600c427a8abd02222142018cba5014205241fe841b0bc2178c642808702520a42016c0531959000e0538acf139a000c51f86348007029c56382f5005a056c56789cd0006156c004cac71462289c3b287788007012448980a7159e29f44e6800914ee00f456380a305ea00b40ad8003044226bc2eb80451dae01943b28a290a8a00d44f389ed039e33cc7818cd715a23bb41f68069014e1d94567802d02b62b1c4e68a2915a227b42a280a305ea08844d785d7009229f4489802307ca0d640188ac7008a028c17a802d02b62b3c53e891309c2160412e8c23138a13d455840319636052c05986a1135212a42418031128626744a388de80d301a41378d0a80d339247078dfb0b5e34b467083710192015c6a1820b19de232c12b896d16662b1c0db82f51d0e33dc5ec8c1711f20b0c5c785950ed6202459b8bcf124216e420585751e0e23c40d88d6f1ada1ecc15383b9081d01960538ac7159e273417a802d02b61de431a403d814e22e45674009814e2b3c45c802d0446029c563804501460bd40ad8acf14fa27344d78009159a1ff401e8035145228c43b2846d0ed2156c0ec88a906ca2b44419893702d6144427e403d80ca029c0048acd0d9a2b1c01682950ffa278402280a305ea056c0248acf139a1d7c31a8bf30a8a1de44f389ed01662b442ad81cf0b9a00f41b2814106be10441a48325069a0d3c1d781af035605a427084ff02f2037c28a819d037206f40e3403d814e00245668acf158e273431a854500ca1b344f08223007a0dfc37b403195a213d40188790807b2b442e68ac7008a028c17a802d02b6073c4d7803c80cb029c0048acd0d9a2b1c01689e101460bd40ad8223135e011456789cd0b9e210c3af863517e61514568855b039e2a6c46f8177007b0edc5578b630b02040a004c009014e151456789cd0c69002603480650b9e029c56380dd007a26e41378b9301460bd4016815b044626bc14a8045159e012453e8913139a19543e8876515da13d4000800912560bfc5ba85a704ee08f44d388d703f22abc4c684cf165221ec104406f8d9a264a034c065014e2b1c06e804904de00f462e8b93014601d4743800d14ca088c02282f519c200b40ad8acf14fa244c72489cd1dae1c2c0eb81cf19e61d9415d8aed0a8214841f9800106ba2b4477686c31702068c5d48d6f059631b4068403d87da029c56380a300ea09bc743800d05ea00b40ad822300ca26bc2d78d431bf6013c0228ce10092244c7248acf139a3b5c6968e5d007a31b408e8367091e232c04586d10fb21ecc57e8e0f04ce2ccc47c81df0b122e3c2298b371cca01a41f68e0f1bf6350c6708367119616bc13388f9171e39940068ac7008a00741f2896717e228dc40180db0fca1e2c49087870b721e1420587810aea30c47838cf311e21c2c65b81e70b323baa034c06919e630c43c081b10f0a1e1c037408b814e2b1c06e80a305ea00b40ad8223135e244c56789cd01160d8c568408b811621340498a290d7a20a4059834115d9024e01680a7158e011417a815b12262b3c4e6884d14522fcc35e85450ab619940e787f5196a1eb2045cacf014e1b8476b826f1d0e029c5638ce101460194111803d18da0124724800d159e35bc0f78cf315a23bb462e80d080eb17b417d406f959e3b5c3f281e904de3a1c016815b014e028c77682590bf215fc142828e80d320cc385403d8b9e2b1c06e82f5018a0c3c050806f090e00f2032c0a7159e2734563802d02b6244c0328acd0c6a20a43b28ad117e6156c12880a305ea15143fa8045039e1f4411186bd00b22bb427a8837000210741af83b70dca15845b1879d0af22f1c586405985ca020406580f2805b029c4898acf005a019456689cd03322b1c31a8545147e01143e88059054220e427a4059814e244c567802d00ca2b344e68a7d0c6a2b1c0228a3f0a8a000c3cd87f903323054034805900022baa02cc0a712262b3c0168065159a273453e8635158e011451f854503323054034800115a2029c56789cd14fa3054489802d00ca2b3431a854503322b1c02283b707d6051c05983a50c2a28fc17280030f361fe41bc8bf30ab60164062814f048a04f4584824f02b2043c0e780b109f901660538acf139a29f401680030f361fe41bc8bf30ab615841928c151226)))) (q (q (ReplayFast.packedGroup 6 0x2c0447a8021003e006408e88811c9201cc0528153049603ec06840a584c2317409780a50106350c0b480570c7615f404c864511960afc504836d182e067c0b8814d0cd22a82052cc6d075a03245688c9b06c6383c4e883770c4e00c476b85cb1dda3a1c58088f5065a006462e808311d604bc6a181690c8a232c1b68c17033a0f0c47c81710b2a2e3c55081bd0cd2188472e4073958e079c17a86cd010e0114132807301120294078815113522662097cac70d4e04bc038813101220544378412f81e226a44ca40e9958e079c17a86cd0062172c0438325067a131c4dc83630d66057407d84b701d22622096ca3d15a204b44d2876102f2323c4e78aa31382265c5778917098e1aca096c179082e2b4425d8c110d6503be0f38221141605541bf8ad10b9a101417a8087008a007c43880f301e21fa4101812d025e108c04980ef0bee295c2a0810f076e05cc0ba8b1a81af2b1c0f382f5010e2b3c14480d71642056c41540d78442035a07fc0ff158d05fe4cd834b02fd06761e186f88303146c161417191f22e3c3bf81d682d73a1c70785af0ace350c69688cb19e630c40158dfb11f22e3c5b68785179a317422c41698442173c40641618d9a0012057c0af0162073a0a6c243047a1baa0a5c41b17ed050e56384f50a421f4208fc2230452342a009cacd04de26942d58911122a0de400981c10295004e566826f134a16ac488891506f2242448b8cf319c20dc40068cef1ade058408f8d2d05b6004c62e842502862b3a0a5c7f7159d050e1b8800d19de34b406481f71cba383c4758bf50efe16241378e8704522b1c647836b17e6083c5688eed0292156c2f685f90b961d545e38ed70a0a16540df818107fe2464636411f823e1d7c5668e4902862b420a2ce490356177208fce49159e2b1c5f78221023e20bc5f9855b15a20dcc2ee8ac70d9e22fc19e84c7137204fc0d64143958e2fbc1b984e70bb9047e72481ab0bb9042e2c48bb70df103be2f580ee8187030c5664109863217e42e2841281ff021c08f80fe820726a435c40ff848e2b6a07ec6e709e903ee3668586815b269405640ef8b7e024a071cd430e21030e3af80c2818f2b441af84fc815b131c3668996814326a411340358046001401a8ad1033226f419e403580460abc567402b84ce305c6b6800d17b1008e0158005044202841f280230bfe2b441ac854d006a122c1f040238042008c19e84c715a215344e340a18142156c3af80c6814300ac05680a0818f2fcc56740a18ebe00141ab822101c6131c2418a71067a122c24883e501420ef40a580c7028e0112050c17d01422b42071c3e507c102b60118005122a245c488890908da173c1ab884308c202b40a68b9480570e04015806f8ab61d7c5f98ace80570014568835901c62b441ac85cd0046245c4848843160a24bc46f806f00561eb2071c48d01c60dfc19e89b911bd038e1c18ad1106e13d456885cd02d20512063c17d15a20d6458d40ad97e62b3a037c14d028501964b48b030ab62fca002cacf049e00c400280ad00de038c563824f00620014056804500de12a41bf803d15a20b644f78b2b0b86175c4aa89590446019425d836312ae1da43ac8bf300ba0f84184863d01d60c4c03180c70dd5038e56885d506c62b1c022803d03621d64071816302b213e407780df0eca05c451440e389760d8c1bf805d0baa12a41908a87010e026424b8c9f012203f2056c24f159e00f456880310eb218c2037cac705e90016018800480d70e0407d4031958e011401882f5009201ac032899513262b3c01e8b3b16560b04568870d0ab205ac1b1804d0c5624dc1d288a9047211b40be406b8b862b3a018c06b00622b3c01e8ac7095e0bd40228049165601bc2eb863513722b440598363086e0922018cad1009201ac0718ac705ea011412781090446149408180311ada1ecc02c8b87159e2b1c01e8b2b036218d42eb8545054e1f4407f403187da39246fd8e0f03ce16bc6798d2d059a149402b8d4318ba206c465825712da2ccc7768ac7036e3a1c13388f9171e0b0c3b58b370ca617545678ed7021600c40568ad28213170c56740e380d61d7c0848ace80d7038c024819d003e01ac4dc899280d72b4412783630a9a2b1c17a80450a7a0e044c985d5098e2a1c1e881d10c9e04ac0358d16833b038c0ce854d15a1067656382f50a7a0114127819d02b22b440ed419d958e06741b18ad0833b0e040ce41db86c617540b18c8709f214bc06f81da833b17bc251860f0339093e567803d10d6001464d424d91b203c2123c9a909520782122c08905c1000e5668229000611e2120c0231a1108fe56684b9158d016602c8ac684770b940058924847326a44d283b3167a0ed211bcac7160613f42bd80ba80db01b456340b981722b3211ac851158d05de0bb8ad08467093c5634047808e2b32025c04b159904d609a8ac68457127c56341ef83de2b32113c88b158d086606987d8842f1f7c5694215849a2b32108c68903bd02de17280b681b708a406d420f8e8e00f20c5c5e90315082e2578ac682cb0b940b24209863e0a5a055c415015506360c68ac682c3002c0b04203916e2b1a100cacd01ba0092082c10518d907e6566800b1a5a110406441f7834234420efccf3102e24e20e2c809038a24840ef840a8017002c56341e784fa2b1a0efc4490006) (q (ReplayFast.packedGroup 6 0x245c1bb86bf0d662394497875d02de00fc01485310a3a00b40e9803300a2019a039c0730c021afc4ca40738186008a014cac715a2172c00c801109ae01941b18cb9125e00fc472816f0d6615340118b3910fa280c01481ff00a1014e01182230452030a00bc6cd10860064011887d00222ce43a286cd15a2028c0298051158e01e460e83810a9a0d8c2e584d7159e15443e087bd1972005c0188587065a021c0ae8a3f15ce0c8c4f485e480a302b405787b0805b20cc0894027896e036a011c6cd00320044563802700a605a4390802d02b20c8464d8022804f009c0088ac7014634b402880c119221e0c6b680d501c501460518d2d004e0044636807301c635b43968ad0804f1d7c05d85cf04420144013809f15a20fac440801107020d8c2a6805d09f62d0415e409f802202ec1fa80270032028c4408e5d014a0fb400881af1c9237ec05d8e0f11f22e3c7328ac7036e16bc6a18ed71a5a3a1c63683ad00e611fc465825709820f0c0c082630b2a2cdc56780191d0e3bb442f8cb916622f3c05a816d03d2266c3d88a370cd22a840ec40278032028c2e78e5d014a0fb400881af1c9237ec05d8e0f11f22e3c7328ac7036e0e042d78d431dae34b4743855b15a23bb442f8cb916620fd426b836319e602d463682cd00e6015c465825709820f0c0c082630b2a2cdc5e781e9004e156c008838107d6027a013c99b146e07645f8833d1086027c04380990d6605440738ce502f6009c07c4051802202ec143828900a2156c251838115a2027a028c287051202ec00880510ce201ac2a68ad080a302ec0088ac7017a014444087b102da2cc205ec0230bc102ee00c8c9a815f23f419e40ad91fe0cf2052c0a515a2006400882210d7e2fe2052c01900222fe4299833d122e131c64d801680e7159c41e836680cb2b442e58c86806b0eb40648adf051900c638c8b030037055c1f0401984de2b34008819915a1004656786cd00e62b4403282af0022029400d8019006a0cf4568803109be13842bd822a806300640328bc68037006c00c8035067a09bc06182230ebe01940518ac7006200640328739178d00c6022803102fa2f1a052c4a3013f0d8c42183e0811f16dc26440358032131c0328ad100220abc039805d138e00d439c8bc6806b0064263806515a20044157807300ba271c3af8ac7003600d40478ad1064a20dc5e3408f80b62e2c43e875f0fe207ec002826f05c6011448a8995135203cc047818880b7131c568805d138e0564563804500f21dbc2a2805b015e073c06f80c709fa2bb41b2867f0761016e52681d30946271c02d83da80bb131c02e40738032019401a8176803b2b4441b8167034a12dc5e3801d064101be56384a913522662032c75f0ab62fca01acac7006a020406682f5158e12a402280f2806b0064366833d098e26e4568836311bd00ae0ee8072803b20dc400401b80de006c36689b90679006e05d8ad106c6004400d8bf100de006476b85cd055e1d7c74380a3044234b45638e5d003a2b441b180191996156c074401d8d9a00d41438163157230ac00e8dfb06d6019200eccf3059a015c2d78d430f3e088456885cd174a31b433388cb04ae0b9c688828702c609ec04f8e490c6e0d8c7078eed07da2b1c4b68097166635b405281a306ea0afc15c8595008a056403a802f144a07145608bcf0ce22cdc07588d3098e052a00dcad10ebe01bc00c801b1996156c00e86cd017900761b180e88037035c4e789d1154601bc00d89b90679006e00c80a3044202ec56885cd01ae221408e8e49158e006c00e88db00de3b5c6968cf3059a015c1578e0f1dda3a1c1f685af1a86397407780ad098a37ec0db8c6d18ba214c40b8257005625b447c83c304c60b0c5c78453037d03be568836307d60abc3af83e10ab62fca074c17711be1b3442140d795a20abc03786cd067a1d64263805d86c6017205dc6cd15a202ec037803506c6013419e40bb80de00640518221158e0a1c0af8ad10b9a156450d827b1936059c44d8363013e13d405d85070a1a1b0c422406f855e01bc568837f06c612ec02e855b0ebe2fca037c01915a217341bf8ac70952028c1108363082e1b3401a81630ebe01940378203046e1cfa04bcbf512da2ccc0528595012d02f64dc833c806b004456380350641029637c8bb70f4900c617a8159017a073a00cc6cd000900465678161025a004425d8417158e12a456886b301ae16c407740118d9a00c400881e1003233943598ad0812f06fc044c0e3131500663668842802304b40f38d2d003231b41d680c9158e37ec0278c9b07da383c3db801105ea1b340188e87010e011458088f50042007c4d48b91049a03c44968c5d01121ecc1108083185623ac76b8e4917ea1e9c57e8ce11666065c3eb82110b2a23e45c7876b012e33846368c9b07da079c36680311d0e171c0b4816b1dda071a04bce5d1dda06fa00cc01915a101ce0e489788033131456381e705ea021c07f86cd0062172c00c8363083a057408f826502aa24fa00cc4c50d6500464428ad101d2189c1938ac705ea1b340188011158e079c3668031045a055450540118032025c07f84c5143a004449f40198d9a00c4110812d03ce34b463683ad01922b1c64d8e0f036e0fb4568836313a2221407483770c4e0bd436680311dae172c77689cf1d0e021c15280451bf6) (ReplayFast.packedGroup 6 0x32c41b83ed1dae0b941148eed1ade1b046fd8e8701aa23ac5fa817103be3204580813b01ca04e409b86db1772184c4db401798ba004c6fd8ac7009e00640088d6f014634b4566822903f200044f580d511d62fd424782e505a21c4c724874915a23b5c77689090d822b3c74380171352269c02c892d01e603d4082810107da0c442e6801d00222b3456780011212009200ece0f003a26a40088acd04522b4456381350b6a0bbc0be808a803b05c407181df0e4e064c0e18705106e08e414183a5045d005e00c8001121216aa009c0011372006400089091899001e1048381014626a44d2882303162f4c56383e507d2049414c804505ea16c461481031392021c18580070641000e2e78acd00060b3a004cdfb0f8d000e06e81a70352009a000cac7002e2b3417282290002180456884d7031e00bc0a080d1122e107c0238a150b6a0b441b1854d070214d423a86c30a6e337a000c009002e2b341148d6f158e39745678019014634b47438ad11dda3b5c0008327122a2fe46fd83ed002633cc166801d080e107472480231c1e06dc001801700020c9c11f400398da159c47580970d4e2bb400184e10b1e2d92001cacd083a2bb4563804515a2172c11480a3121612dc27a84e7000600dc02a8b6f036a15f4263827111e6309c63c4023803200040e681cb05b5007600c8001039a072c16d80090032000448a8bf9064e2b4400b83630b962b341148ac705ca028c00e84e1106e13d401d80230d6611940148ac7130900a663680291c92023c2578433163d00a6568801700462b1c0048019000224545fc8327003a138456684df09ce383c0db80a31a5a004c67982cd07da37ec1b18ed71dda35bc72e8acf1d0e159c475809716de09ca011cac700120064000891517f20c9c568801d106e00ec2708017159a137c27384f51c1e06dc0518d2d002633cc1668dfb07da3b5c7768d6f1cba2b3c74384c7098a01bc63689f30ace392447580970d4e0154119401d958e005c7078ad10b962b3411481ad012605242fc85ed003a152444f8029098a008a014c017159a08a40a48ad10b96024c2fc85ed158e00742a4889f035a383c1b182e5159e187c01180c5022a045c274876507be1ee414c89c902ca02c406f88f2804739240048019000224545fc8ac7002e06dc0518d2d002633cc16683ed1bf63b5c7768d6f1cba2b3c7438c6d0ace23ac5fa896d1666042c2ca81bf171e23e462e81de803b005c5668ad1045206b472480011c1e0c9c1b18bc7003a00240008915158e2b441b185cb010e1acc3a584c700de2b6a00ec4a3003a002400c8001122a2fe45638017036e028c696801319e60b341f68dfb15a20d8c76b8eed1ade39745678e87098e13142468c6d09f6159c47580970d4e221c375401d87c205da009c001064e2b4400b83630b962b1c56682e502ce15640cd8409096e13d45f08837046207ac0f981f109d2086400e83dd010e1d2c1ce83a104390006568801706c6172c0048ac7159a0b94567801900020c943b18cd717e60cf4421855b00461acc00983f1009a07d40f688cf027e13a2009c001159e1d8c66b8e0f158e004c56885cb0012005c4218363064a2b3c3b18bf30ab6008c2328acd04522b1c17280a30b6e02340d684af048210cc0c8836b02fa202a009ce490052005c32d8012805337ec0db8ad1001200644218acf0ec6335c7078bf30ab60cf4014813f0e0e33840154029802e0fb400c80a31a5a33cc1668ad10012210c6b78325159e1d8c66b8e0f17e6156c01185cb1dae3bb472e8e87123231b42b388eb012e09d2011cad106c6107c25b88370f25000600c8acf0c4e323c56380170012008c70781b71bf62b441b185cb0c6a0cf44218545147e0114670800106f2289c2ad802d159e189c00b800915a2172c1b18019191e18d42a28a3f158e01140008379144e156c0518d2d19c20dc40648acd0fa2210c19e80231c1e06dc1f68dfb1dae3bb46b78e5d1d0e26a40a2805902861034475809700b600a4359841d09cd00b64ca89170d6600ac568801706c6172c5668ac7019604fc0a18030805700640518d2d06e2032400b83ed15a20d8c76b8eed159a00346b78ac71cba2b3c743840d11d62fd44b685dd1c922ccc0858595037e2e3c47c842507e233dc67981f50ba100065638acd0fa20b9400c80011222139c4ca8029135208cc3d5838303c5008e567801915d60cf448888f710ed0026019802d19c200640118ed71dda005c56686d103f22b1c172800d1ade397456780a31a5a3a1c20688eb03422fd41f680450bba392436586c70c4e323c6fd848f007e00645678c8f14aa2bac0048635005624440ac81550a8a26a425180fd076d00fe707896d1666042c2ca81bf171e23e42128cf719e607ba019cad106c6172c368801700532b1c566807d04520b940518bb1005210742be867c805b008c5678a3f0d961b1c3b740298e962c42011c017159a08a43688ac705ca180416881a7035212dc0c78ad0802f1b340088ad109ae01941b1802310fa005c1c0872d0ebe142c1118029158e011429e838101460bd44d488230f8a17bc1f4808715b609b403b809100e202a42314029805a245c0148842805b00644ca401795a2006400889a500a601cc0298019134a004456884d700ca32e4563801705ea0d8c0118b390b9621f43f78843132a))) (q (q (ReplayFast.packedGroup 6 0x4ac586401d958e004c002801b042a2b1c5678011000a004c35e801b159a086c1728731003a010c0188049147e157c2ad838100562b441b186c306220c0c01b85f10a5a230466e8bab04d21424019858a80932b1c566821b032a0114347853d016e32545c381fc803b00fc19e401b958e001456686d101a6264a007c013159e003c2ea8ad0801f2b1c0088005159a002c00e828900f6023410d82e50036003c00e401b841618d42a28a3f0fa213d40f2400f958e0014566807b04360b9400d873104d20e144b8821f001e06a4362401d958e0014566821b15a2004400582e5011a09844b2804900360d8c00e8429086225040228106803b2b1c0028acd0436002c172808d04c22594024801d0b562b1c0028acd00f6086c327868f0a5a0284025401b958e2b440028acd00f61b440678b430035012e35882f280932b1c31a8439016500765638acd04360b1404283450155006e5638ad1000a2b3403d8213072215341b18c870d5600744c984c7137a13ac04c801a808f2b1c566800b04360b943094033800e00ca020c21b061a0a0201fcac7159a086c06982c5095201fa01ec32d04d5000e0018ac68077146c0c08b8f0b2a1dac59b802e800b1b3400240378baa2b42019cac70a7a004c04384a302650006000817e802b000400a400580020012018c001042d00be0008862805b00040dd402b800206e2014c0011655009e0008128804b0004088402380020432010c0010b85007e0008a2c803b0004070401980021df200bc00100d1004e00080488023000401e400780022cea001c545008a0eda000c0190006326c0038ad106c6172c008854d09ae000c36688810702000448489b9158e019400986eb0dde00740008011000e2b442a68ac709ae0194001888113721b3400986eb0dde005c1c08909079211340538cff1045007657f803111b2021c56c8445014e33fc4d48ada802700741108ac715a200441c08c6f0986004a00ec011158e14e456884d700ca0d8c2a6800700061b341c08001137230bc2e3867118de13ec03584c3088e115c14c8087026202fa00bcad500d6111c043813115b1004e008853915a20d8c2e5854d09ae0e04000867118de13ec228844708ae0f941f483eb040e053c2f1827b0152058c080828a80072b1c0088acd0c0208a41c0800112122b3c29c800306060c4456884d70a9a0d8c0918141089a27241f08200800f2b1c0088539000e2b341148601018a13b41838319023604640098ad100220e1c2a6814106be260a009c00700960042003c0110002006448483fb000d002670780088023004c6fd8001014634b45638011009e1b044848acd1ade3bb476b801719c20dc4064802b18da26e41b388eb17ea123c0168e4900521b4406583ed003a008c0008019121200ac4dc80290da226644d4802d1c92004c6fd8ac7009e00446b780a31a5a005c6708371019231b41b388eb17ea123c62e8045159a01d45688ed705ca08a40068eed0d82007c0108b01010e065c1268adb084a15c403b83c30d5a16c43c082450cee191c0ea402380320004484802b137200a436889991342269c0168e49159e1c744ff88c9111a2044011401d804a038c013801c804b00647438011159a2b3c0b88e0f12360092014cac70032004400b802b18da000462e8045159a0b9448480291ade028c02081ee805300a449689a90b5500a60008acf003200bc0148e0f104a09544e882da805300b472480131bf62b1c0278019002235bc0518d2d002e33841b880c9005631b41b388eb17ea123c0008acd00ea2b4476b82e51dda24243608acf1d0e17e41f681711e023c0c32380291192143c288851315662584136809d0c0d00be0088ac715a22b34114802f03660372016c01103561772015c0a3158e00445668229018a00ac01685b7011a12bc1208882805b39240158ac700222b34062807505ca2b441f68109005a3c04781864700522fc42878ab3041a0482016c019002235bc0008017158e0c5406a8acd001a028c6968ce119e633dc21280131bf60dc406488eb17ea0f0c0278519018a011476b82e51dda24243608acf1d0e07540b886771c1e1e044da8a55104a19bc35688870dc6049c4e5402b958e004456680c5173d005e0088acd0452005c0d58ac7095e08ec051808d0b6e0b945d8805f04820c82014cacf1e023c0c4c88511046a03641368134802f006400089b912121e745678749002e1b1c66a4017800226e40088acd002e246a013c011159a000436889b91235008e00c800112121b445638011159a03144dc89991342269c62e8ad1019e032c41b8c6d1c1e004c1f68d6f1bf62b3c0518d2d0e3a27fc0c6888d0106008c3938d430112006405185af158e383c0db80111ade34b41d680c9010623ac5fa800902163bb4743876b038e2db43c2870d1669008e04d83010305005e00b8001003224243688ac700222b344dc8999135208a456880cf019620dc09e801300ea01140918bb909ce13d409583bb076a295c1f381c319be0b5a00bcac7008a005a00ec011159a2b1c03a822915a2033c0658837027a03143688001103a19ec338801d030e0f640c2855905ba0c5c5f289c90e550076563801900222b3406280010e4e2b3c48486d1137226644d386ad0ae20c04009881d1c1e06dc33d8671014601d46968c6d075a032462e8ad1019e) (ReplayFast.packedGroup 4 0xc743800f002639241728acf1dae007c00380290022323c07186351bf6002461a88fb07da23e4085876b0076165459b8f011e0603dc00a899113ca22ec0768a3700c23992000c005002600344dc8ac71dda2b440028acd061a383c0018e87003a003c0098e49001634b410d8d6f1cba1c342ea836305e222145678ed716d600c400c80b9036e350c31b8c6d009a00d45f8800117ea2bf2006c01b158e00ac5664003958e001456680d300562b1c5678023095200740088005159a034c10d82e50c6a15140228a3f001a21cc3b28499149a000c0a3806280570c340c38750801b2b1c00780051ade2b3410d80d303f2002c00e801f00ae2fd469687e105ce008c6fd848f1c92003467980110c6a28fc670837119de038c1e1810b008a3bb45688ed70952004c01485d7000e0b945f9837f19ae156c14d800311f60e941f5876b01da02542298c6d18621e043c28039005e12ec1b1895100da2fc2011c02d003b2b1c0028037003a131c4de8023008e2b4464380810a5a0e3410a4023958e001400e8013007e16ac0188acd07021af401b822500562b1c5678a3f000a0074566821b137a0e042638011003e00dc01082e50e92157c2ad8ad115fe0d8c02e8815138e01042f0808710d227a40b68023007a1542015c04917a622f441184e7021e)) (q (ReplayFast.packedGroup 2 0x2094102801680032b1c0078005159a002c696800119e60b346b7881b03ee39244758bf50006007400380270012042c1f68dfb018a004c00d89b918da383c7438acf1dae007c008859501c618d41318a3f166e33840b58014800f2b1c0028acd001634b40008cf3059a35bc40d81f711d62fd400e8eed1c1e) (ReplayFast.packedGroup 0 0xe800300022b3c010802519ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840082004000000800090000000000000100080a00000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840082004000000800090000000000000100080a00000a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840082004000000800090000000000000100080a00000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 77, 79, 87, 100, 156, 159, 175, 202, 213, 219, 230, 235, 250] 0x4000840082004000000800090000000000000100080a00000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
