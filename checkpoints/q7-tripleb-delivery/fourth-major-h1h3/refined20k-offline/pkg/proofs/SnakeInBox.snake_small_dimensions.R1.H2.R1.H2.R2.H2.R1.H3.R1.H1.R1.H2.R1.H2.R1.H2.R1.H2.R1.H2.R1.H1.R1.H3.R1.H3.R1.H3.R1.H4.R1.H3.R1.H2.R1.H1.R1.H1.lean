import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb956b236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a815) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x6a054)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1a432845) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10813f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e871) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x130830))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb355f2bc)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1d239c728e3)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3a472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109153) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107147) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a177) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc568ab)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x20220438861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758730c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10218428821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x16228448889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba56d236)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x10d1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d432835) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c668cb)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x15a29451825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10615f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2022043c871) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc6d8623e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642a819) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12e25449883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5602c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da334658c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc4d82302)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x109159) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa25449815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842f859) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c147) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8569236)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec578ab)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc8589310)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434851) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb1d5c2b6)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1dd)) (.fork (leaf 0xf21d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c668cb)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10a13d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc658523e)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c32863) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd219c32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x123816))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6584b)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4581300)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b897)) (.fork (leaf 0x108a0f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc7d8830e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5589b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbbd702de)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x115195) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21e42c855) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x105153) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 2 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104147) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc758723e)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21842c855) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x109151) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c4f89b)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f42e83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021c437851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8d6a236)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120810)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31bc6388c93190e2c3c642451184820ab662f8c66848708946274241844a04ac62a4225855a144428982410486143c11245138a063082288c4e31861143e5f7863717e114366d081e91b45142e6ee81d11bbd141e6f588ab1bd91416750899f1d3d0e661cc8f2d0b1e3caa1ccc39915ad0ace7a681f71e9d096e7aa81f91ead08c60958c5904b6138c1188c3482570acc2828503025514162718c328a07306c56480931839062e66a8acd19ae062c56a45019b9e22146e844ef84ea093c274c08b1591139e1318ace89cb06a4453897489c730ac04f8c2c895f06b4255c1c3035504c63ab816f026206b20b7c75302de1d5a253c3cb078206aa252cacf02aa102a24fcad50a5a0982242c57715ad11fe138827304ee06ac1de843b15c111f61c3822d091e121c0598095035511ce441894a88e32b540c184f488df2c0c128444584e6050412944418b2e09dc127443f82b6098a21dc3bf070d10d606180c5034510c65688933171624d220bcacb0d6605ac3574411865e0e02205c27304d5101613a81aa87eb3b945098ee687e7093457f825087df2b5427d8b4309e90fb6262814309190fa622b84f487333cac796839914fe2b421f3c96512be06b21f0cd0f1a490f766ac82791ab50f6649b8ad087af3c540f68f16813f027c33e8aca87ab390c72b43cf9d5607ac75643bb9e6e0eea1e6cb470af10dee1bd8f4087770dec79f43b988960eaa1c2ca9907090ede3c486ca87572b5c1cec5ad06d90e6e77284c71dcd0e66795859f1e590e16441894286f73cec0f78f3c86ef1e843cf81a886e7227c1b5436d95ae081c2c6857886d726644bf436983de172204fc09f159d0d9e2ba8ad686cb0d5c1a981a2866f0d6c19b436395ae1e3c53e8a60869f1bc43a94349938a271c0d4434788ba0cfe2d68570867b254419c433b9312260c571433992aa06b219bc35903450cd6084810b03550cce567826d163a09a2198c3d307a2068a197c3ad076606aa191cf5d1ed908ce1198dba861308cc6dc4307846636da181c2331b690c061198db28443088466942fb8442334217cc221199d0bd61108ccc85e70884665422384463312178c22319850bbe1118cc085cf088c65f42e3844632f2113c227194d0b761138ca485af089c65142c7844e328215ac227193d096e12d8c448567096c62142ad84b63102152c25b187d04ae0958c2284830904609429b84823042121c243180908a61218c02844b2fd4112822917cd0a1e1128be2850725dc5cb897a84df2b4c54c888313f909861aa84fc84bf26644ba42578d7a1afc57142398362196c32a42339b5e06d46d8422d86fe00bc1c34227993606cc64e4223997232ec0afc6f9159e057c5694221998e0734664421f9896087c118825b1902088461a8c4518ae087c6418c5f18d108866388c6f18562c1c616421f84be098412d8c47046230e412b8c290482306411c8223044e08b41198221043e3dac7b48ba8843f087c5db422184422f12119c233179d08b61168bdc844f089c5f6422384462ff211cc2391815098662d8c4a84bf317c6364225844a2f440d78bd2844b08945ea425b9876070c61e42318256095c613412b84b6097c1188229044a2fdc5fc8bf117ca2f9c5f08bd502562f4a12fc243180d096e1208c1484af095c12182391811095e1208c1684872ffc0e08c00848330340d88c0e8473088c1188bfa8447089c1118bea844f08b41138bda845b08cc1168bcc846708cc11c8f691ece2e9a11cc21f176908ce1108bc28463088c1148be88447089c1118bd8844f08b41138bca845b08b41188f671eca2e92118c21f176508b61108bc08453088c1128bd68447089c1118bc8844f089c1148f651ec62e8a114c21f1761089e1108bbe844b088c5e38225044e3d847af8b9e844f087c5d6422584422eea111c223044a3d8c7b08ba0844b087c5d74223977a08865628bb8843f2b045d541f980122d7400541f780122d6c00541ef80122d6400541ed80122d5c00541eb80122d2400541e980122cd400541d1800a2bcc00341cd800a2bc400341c3800a2bbc00341c1800a2bb400341b580022bac00141b380022ba400141b180022b9c00141af80022b9400141ad958e2b0c56f41ab958a2b0456e41a995862b1c56d41a395822b1456c41a19572002a0bec9b3001505de44a800682e7222c0034171908e002a0b7c6fb000d05b6343800682d71a0c003414f8ca2000a098c649000d04be31f8006825b185c001412b8c26000a08ac0070c220012089c0070c1e001207bc0070c160012078c0070c120012075c0070c0e0012073c0030c0a0002072c0030c060002064c0030bfa0002060c0030bf6000205bc5e9001102d629f800881670d3c00240b186920012057c347000902b619f800481530c2400040a586060002051c177000902860b98004812b05c4002408182de001203ec16d000901ee0b5800480ef04b40004075816e0012038c0b3000901be058800480d702bc0024069815a0012033c0a900090196052800480c701ec000405d80ee000202dc07100010166037800080af01ac002404980d20012017c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e000801700050056000801500050046000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x13d2351c18303451a8616f82b082e72384472817302611a7e4de89bf03511a664de86988d3b283c50881ac8d372b340f0804103791a6643185dc8d2f13d459184fc8d2b2b442c880890b811a4e10e821b03451a4656482c3010a163a167c2bb059e2052347cacd028e06e458f81ba8d1b02442e04689863e0dfa343cacd058604ec0dd468581222b42341c9c1138606a233fc9c110f616fa212c98b084a2b4233ec98b130e2b2402183808cf72b54224849e8cf32b240708b0101b519d61aa856089c73aec74b84e28ce739cc742466f9c96397a304ce271c75181e6fe8e108a3b37f470b450b8a3a142a302cd5f1ae512be2578d488c0734cc6a445fd9a66353a1e5c3cb1a4917ee6748d008317062c67d45f399d233ea286c5070c1238a2283c5070c0e384a283c5070be60be42868dc48a0f141c6ff45f38be60b9c3028d8a8be717b43018d748bdb17ac2fe8d608bd712bc2fd8d4a895f12bc2f98d34895f0f2c2f68d2687970bcc2f58d1085e7062c1798cfc83170b8c0c58cea87830f2c47e8907078212ba335c71b0a2d0ede38c89bf03661bc436b83b6850f089463a828707af17a464642e3844a0b8c191c32318ed0e661eb83988c17182c1cc461187ae1842333c60b0c2119967708ef28cc73b8c77846619dc23bc2329cec11da119467608ece8c9f3a3c282464b9cda39fa324ce6b1cfd19167218e588c87387471946419c3e38ca31fce1f1c6918f61848e08846735fc11946399b0208ca313cd551ad518966ab8d6c8c4334b469f421f843e347230fc21f1a35089630f822518a1187e6268c6484b73d1412d461d9e86096a30dcf451e91185e7a18f4885bb0b74682461585ba340a10fc2dd043e341a152c2a519d90b7630a82dd04870bec1788243048232d230ac2a519e1184e1528cee84b73d1c12d437b9e720dea1cccf290731184679383988a633c94298460f9e4614c21ebceff07ad182e77e83d68bcb3be42f3450f9dee1792282ce9d0a1d140e74d8502879f3a641e785051d490f3e1e78eb08c13383c303c5071bf50c266e58308860f372418343039b8e0c0a285cdc305f1141e28685018a0e142c6e085011ba5142e2858de08a0f141c6f742339b2208ca17acd8f05e90bbe6c682ee8a3b3624173450d8c0a0c06180850d1b0e14746cb450d8a1a3692302cd710c0735742fecd470bf734c42f9cd230bdb34342f5ccf905e7062c67342e399160a1a0c5c5e903160ad617982e3195a322415a418b831633622f4cc7306473134630422997c208a2159cbdf0451096e191825b05663d4a12dc25b1eb50c8e19185e905663d422f4c25b1eb10f5e1eb8f131e023c221ebc3d71e39179e2f38f111e023c1a2f3c3d71e3517962f28f0f1e023c122f2c3d71e31143e28785051d51143e1e78eb48a07140c2828ea68a070f3c75944e389c6141475144e3879e3aba184c30909c614046ed44e38a1637a2184c5071bed0c1e18383090a023762184c50b1bcd0c1e2838df486070c0c18385011bad0c1e2858de48607141c6f942f985f20c0c2808dd48607142c6f142f98a0e37c2119c23305f214746cf42f98a1a36b217ac30905ea14746ce42f58a1a36aa177c30705de14746cd42ef8a1a36a2173c30305ce14746cc42e78a1a369a152c2a5058f0be41218cb105dd0a960c58cdc850f0a1c14dc2f505ce0b1c65742878316336a114c2a509c6140c14d8229050e143a2f1c0451591178678585151e19177e74a8e930bbe3a4c2128e948bbf262c56845dd836a229c43e88588bb306c4042807e8baf06c405d809d00fd11be139814108de11122e9c1b5062a1134186435d86ba097a2e4cad714f627045304347868e2b5a0dfc78b047106f656681bd162206fa05cc1c3017117162bc8ad68ae315c456b457b8af62b5a2e0c3ff15a116fe0da88588b7727fc56945b9940e2b4a2dbc9fd15a507de0fb85e08b6b037456445b192622b422d3c1b50619165e4998ad08b2706cc099440388062b4206bc0d7159103860708ac88b1f036456440db81b62b2206fc0df159116060d780328aef12ec569457589722b4a2b6c1bd159906e60dc8acc8ad713ec56a44f589ea2b522b0c4f915a913de27b8ad48abf06cc365426784ce2b3a17ec269159d07a60f482fc8ab709ac56744fd89fa2b522a7c1f9157d152e5328ad68a8b298456b40ff81fe2b2a07ec0fd159515062b98ad68a7f06c432a45118d5e2b2a266c6b3159513260fc85ec85af13242668ae084870b5c2888c8f1922321c6428c5f159204446378c75048514462888c5f0487318c1218c4a8a7b39bc1f38e708a7320445be8814837706ec566435f86be0d840d1453592ea2e544bd450f8a1e2fca1ccc3991e6114c61cc8f2e8a23144463d45038a06307a271c4e3185d14a602080570701149e13a827303560c6c23f83868a4b38841da8e228a3f39bc4ab8e70815f0dfc05783808a3b365441f8d928a37388447b8e228a332b2406c8b0901ad145e41d880e8a2b29142988ad28a270e1c57b8382855b254c4a78ae284632b240708af701b9089e209895715a1088e25a8ad2844306bc30d421f8a261454095c2210446090465b8227043e312c0958c530559087e62f823118d231fc10f8c988a2b062c670451399e6339216ec18b19bd090616e85130a2231fc120823118d5144e64a851118f2) (ReplayFast.packedGroup 6 0xaec05f85d505610b8e1718c4a923f34e46a688cc922b211c70c428d865e0a3438f491395aa17540c384f6921f064c350490d8f1a14e2485ce21094e388a484c2ef1ac635da481c7fb1d8d01c603881aa85df1e14177450b8f0a142a17ac78505e918e63c2863884671e1411945078f0a141a286c7850a191b8e564807d0dc505ce4d181728b0f161c0fb4679959200f433c48ff95aa11742b048f995aa23d6224856091df134426981aa91b7115c56a48d395aa061c27a48cf9c42241c71148cd87ba358a462c58903ed22fe454863311c122ee56985b7173216ea45cc987113e25fa45bced3092e3b52450ca790f59226605480a511311bce37986be913326645668ac90086200244bc8c90261225621289870d7520063f7880091270324447c0c10f711fd63fa87fe911b19dc288488b86ee1eb2443c08b0fe5220656a818707dd21d613b827115c121c639d8839102d21be567827302aa1eda434c78f0f2206a23e9c42b0fa51e166c288391b050b763c282dd10cb217467f42dd85ba345a42ecd091a162ca467b4859840611843c14857965609223e2c987084a1f1405885c090ab0c541bf4851947a240c471470383121c0a0f1cac90846010c28c41df83c6077c570484f83561f8404780658fea1fdc03280b883cb33944128acd1a2634540f28cf70be52136568898b0b2d1a8610086a08fcb09443f280a1065d194e19e81ad10f2252a328c99d12e918963128d511a89177e2ef86528a0b141432943038a0a1942177c2ef06051e1616e8d188ca71e1432943098f0a3b32183c3070d8e0c247054849860e381a423c3071c0921167468502908716cc567483985962b22374c0210dd120de32d86bc906b2b442ce868c8e0702f4381482f95aa2924521878109f920b633a8ad48e871d0c56848258c2617ea406ca7d0a95202e3c685449013051c56648079d16140a402c5df0ca11fb61fa8ad285e70bcc1e583e103ca33da274c5650a921fb45668b110fea0a0c21284e90fbd1fc63f8851f15a120063e7837e80cb0194033824e8fff2b2404582308ffb39dc3fdc7871d0e0f3a3fcc6b3159d1fde0378075049d1fd60348071049d1fce010801f00321f8437447f19cde106473847ed8fda2b3a3f7c9990a691fb62a48565004200643f084e904991fae7108b451c4519ce33984e28fd31c742b047e79596268c28846f595a613140aa86f4830b06040c281a28e8f1d1c56447e5849601ac12847e39a9a358a171cac918be0b8a374c3350dd11f8613984048fbf2b2402182c301ad0b5e01c837e821b043408782d706691f764ce85348fb7068c21a85808fb30e0c59b83808faf0d243d5402f805e012406b47d5817602f40d147d388422b823e8c0af0a5206aa3e7c42512f51f363c28eca8f972b340c181ba8f93261c34287c489a313445098ad28f8f03f458480fe8f8b10944c384028f8726644a147c1914e193a3dfc093159106ee56681ba8d0f2b340c18ac900861a1a3dec381007e149a0ddc043037510461aa84108f73097c4cc88a909c91ede567855b160a099a3dac2c304951ece21186ba8f63290c13747af933211ca3d6c9bb0f572a6453547a9904a15b20fdce0d1c5638b428d8df90c0d07d66848d0b03ea07ec0d5407d837601f42b647a78496020412747a586320e1a3d1c63509991e76086810f15c10b8e14382e30f371c1c63747998b1a1bfa399c83f0ab5193e4d189748c170acc30545df8bbe193a271c7330bbe138a287c2b30a1d0f3e2ef83ce8c271784309450b8d8e142a181c6c706050c1e36383068c7b1b1c31e42a58bc20a9216ec5e105b9141e2f086c70452141a257c5e1045212ba2f5c5e1045217aa286c2290bc21b1c2868e3a831708a42f0818a8bdb08a42f085ed1ae50f2e2f0822907950bce2f0822905e50b8e2f0822905c50a1e2f08229050d1e5e10f86208ccf0acc333439985660e623cac2b30c211e4e15985e48ca71ccc32946518e661942281c5df0a0514162ef8e910a091e1e3998ebc8f0b1ccc75f478382b6164a3c0c44915a51de61ee8d668e9f2b3415d818703751d1e06f8af50b691d0e2d88b890b2d1a3e566804305861a3a3a0ce210782388a39fc6350e7b290c470473b907e2b3c10383328e6f13d45a884f68e3f0ebc1d88ae08df72b2406d8aff01bd187e56a817f0ac118562ce86fa89a7284c2698ad2843f178430f861519ee1cd438f821e8c2b185410f473583ca338a399cad51d6e115c75c45e19952052465542b38bc22b52114c2290bc60aca38fc2a505b91c460a381ba8e1328a451381ac8e0f321c0888c848e07014401bc0370b011c064418a088dff16b42be46c392861b0c4a5816d03591bf67768eef07363b4c76c46fb81221bb2143cc5f050d1be67008e148def3b945148ee683cb34240f28d0a8deb2b4c1118b3d0ae91bce4aa8671128d1bbe7638ed88ddb051c12546e9813602e2373cd090ede342a372c94b02da250a371c33501b51b8631a8aca8dbf321c642811b024206aa36ac55f03511b3e7338e7a8d9b03dc075812f02611b1e6de83211b7d1b0e43a894b02ee23aa360c22703551a5e34b8ad48d7f0cf40d6887512951af633b853e8d77010c1bf46b384ce2c6417e46b18e3a061c40746ab959a051c355818903751aae5668147062a1a8c0dd46a78e361c640d446a58e3a))) (q (q (ReplayFast.packedGroup 6 0xd6c4cf4b6d96ae2b2c5b384ed09d62db414180410036006421287d103792db61418acb16ce13ac2768b570dc62dae2a68569084a2dac0578381159201c4161808b132206aa5b5c04315912d9e32885d516aa2d9a4afc0190036257a5b3c8ab114e22a41bb8b5d8fd2145a5abc89f16b215a42a686e315920b0c04887a71586159c4bb87c90f8a01d45ab8b5b8fba2b2a5accad115752b7604687468dc726642ea878d16b20a0c3f78add0dc62b2456d87d50d0d1b8e2128ac900861e34167835d0d6202bc3714b599596145c3e0863515d92b764cc85351592010c56d883b15961a1c252c7d50506109437d8b550a9a2b7441d8acb107e0a0c2128ac90f1a155c2b484a515a60a1418d83350286123403d80a30e6512960218add0f1a15342ab85690b9617445aa8b59094a0a1419a810d015a02bc275857696b30fb418d833496af0cd456d86870cf306ac3ea867896a714dc1aa861e95bb2b745a7c8ab04bd2b765648add169e1eca56ecad115b92d3e56485670a9a2aec346c4230d191ba6212836a850b29ec3d6427d8dd209f41428ae095831e340d486830dae2b0256dcadb15a22d3c5a8c09115912d3e56d8ad10ace15345a7831315a12d3e2e0842315912d36353851695b70c5456d407195920b0c3d38a450fbe00bc03843d9855a0f6256dcac9002e005419b8ada96832d0456b4b499072078c5664b4785c6184c48fccff14ea247a5a2c0851675062e5658c710e0e062a0fac1f515991c463888acc96872b2404882c303c517ae62f8ac9159631c438385ea932305044c881c4968316b41b34b3995ae29e459c4b3d9612019259dc1470f692ce63418544966b04fc1f94a2b87aa1922148c5cb14550a2e1d683b305220a2a599c5ab085e1322596cad70f1a2ca653e8b0280cb1f8403281aa964709cc590c2751259203656b878d10192c7e4d1829592b225d2148c295052206aa2d1c45d0b452c6656782e916192c4e77a879280cb022c0324b118cee250a587c17f09ed1f9e40a814f0fcd2c3656785ad02ba139a585cd370fc628c2584c2731611016656487d50346176402c87a7066a08c2584c14507e52c1e22884fc9607152c5ce854495f738bc322451b8a3637e257cc45107dd2bde56682c303751d3e56681470e9d234e56a833711a52bd619e877305591c4616187108dc31b843f34af38c36096a578c883134e1cfa577c635082d2bb641d86a711192bae35184f495d339dc4224973959620ec4d189728c5f20ec3174ae7884221d22ebc21d0bad161e166858695831a9c36a45898b122b02572c89311150d1e10d834695bf01f40d549ad95be097a30ecad3153226b230bc6170c392b7e56688ab15bb2b2456dc89505051db63b5876d15c52b6614385f2958f38bc5594ac38b2202441274ac18b061e722d1c5a3141d2aee4cc88b894c72b542768acd15920b0c0a381ba8bdb39a473d45eb9a5e17ac49889930bd9293e0f881e8851b21d41e18a4e85170a34145871e83030604531476f9a121dbc6854639886a2b22183c639060d273e1198306937318e431e461b939e186a30bc9cf0c2d19164dc8644957326e472a4ab39372394a16ec2dd138126f668a89bc94c7080c531492184322482374c01f0dd1247e48f8ace895f12bc2854aad810a175a555ce7b1cb6399a554c839057620422f6c5ed0a1502de05b84e693fb2a844fe491f9a8a247a527ca4f0fc12a9672d8e6295470ddc450484f88de16444274a9d8c0628d44e94a9b933222fa257c4af15270f74302462f8c5e1d4a0f2c1e51379272671689c8919b23345674a8d86123b72543c6e70e812a167108e23119e27aa0fdc9c90fd607ea53fcd7b05e929d668989bc94cf0eb43d24a6382761e0a52ace2b1391095e5068a0b159620ec31a84cd082e095c34e439f872a0e7c2894a53805e06aa527c3bd10e929261088213034529161268b11049d272e4e98d388a6314c44e54985930a099a51bce2b1392393a51acd091a1607d40e1876e9467398c3fe4a319aee0bba462c7e104a90b1616288c4931f3b944c78ee6945f19cc7644a2b859210ac4624a298352289e33b81be942720ec28b8b811025283e2c185c49413181c4eb47c78f8e2b2a503cad714fa202a4fec83d0a9d1bce4d386f28eeb33941794135829a04d23b7c76f0eea06b24fdc8630cfd267e01a899e93d723f40d649e1933225f24edc60f1395276656b857f0b4a1712179c96118960bca4ebce370c11191671b864487ab38dc1ea44af9896258425745eb989625842f5418b9896062a2f6cc4b12c217b21e5cc4b12c20f2a143cc4b050d274e4b083e08f2f25843cb421f92c2087c4e8cd2d1a81273e4b2837a939725941dd49c99c6e38fa4e0c9611a5526f64b08d28937338dc72049b38c6223824d6c8830b71267e0238580932f2b5c2bd8b2f0a8114360a3858d090d141e4b08e371896141c304896f0a19264e1ee8d4293230284128498f91de070c384498582be1d4a4bccacb13461e8a4b9c41702e504d609a859292e3203456b496f8fd638324b2c96515a63ccc5538f3492cb3ccc4218f3492c3347c1048d208ef32b3c6a28d510ef108261048ace920739dc481495f808210424aec7cd1db9256645388a903510f6619d83d89273108c16b46a383121a8a498c6050a1524b60d5892b807e1042490c2e1030e) (ReplayFast.packedGroup 6 0x19941fa8ed48fdb0e6c3f64bdf97be1de261ccec31871311656b8a8f101930e661c86fd0f2630b46228af2988f30b45794c458732310e3328c3b07363b4a620cec7187130fe70686430a362f8a331c3090cc530f61848ede98771f343314c398f9a3b7a61bce691cf91e5e3cb8626843f087c3124c359e3e199a619cf1f13b530c67908666985f3c843ca4c2d9e42276a5dac0e51769161e2e5858697a31cdc56a42f385c60bca412cbd115a50b8e171882498570b0c0a388c58116081c2c688c498530f543254c27959626744464c25863e24e2611c7bf169130867018e1503f5307e01180211215044e08981151509307600c801b1215046e08d8ac8967f010c211831f099e2cfc1be4c1b978e393a60bcd45182e2b3a60cca5517d130567008c14982f272c6064c1597ca3002609c5311dea143a529cac900862e2452983809823163459e4c0f87ba2c2a606cd4d18170f744844c0983122b32603c3910f8d301641f82fc97c338045f04c039c061472073c0e501ce1ee234dcacd02fe1a6a5bfc27516fd2fbe67b8bee98032b1c5f58bff92de38525edc3ad17b50ade0c382b705612e2e14687bc85c70b8c53a89bd10ba2eca587c4d30ff62e8473b456d95aa26ec56b839d169e2c3c5c58bf1013e27c44f789ed15361a7c567814f0f5e2dcc2d6820710de2b345ff89990a6a175429c8839050617442e589570cfa2b24146888700861cec3e886b10ad92ffe5a18ad0873b26ec56b88db159e0e72587c8db093e2c3c5c6c9bf0f712c3e56789bb15ae081c4dd8ad715aa2fc404f8b8b036217540a78bfb101e2c3c408817113e627bc4f688db163220f45fe87ef15921ebc141825f11b205f40d0875915ea2b445c68acc95eb254c3b68af497fb2b54296882c961f20fc1af8acf161e10fa5fdcb4f15aa14b446d87e8971727c44f78acb17162fe6588869e97172b2c4f889bf13da26cc4f689f315962b544dd89f1117e2fc446d8b8a9367268c4d94bf78e3618ba5c5cad716d22b541aa8975025a2e2a4d9c0c112b226ca45fc52d134622fa5c5cad511fe2e2c5fac83b0fd21d4a5f9c71b14252f362d6820717992fc64f787c295d72bac56a4bef850e33fc4de8ce515b12fb63cb89ce97d738c45594be99c622ae25f3ce310c892f964248e1a97c7211c3204be1908e386a576caed1a752f7e5768d3c85bb0b7469d421f85ba087a179c2f30bf920961798d3885c70b8c4124bb581ce2ed25e8c9c717a12be657c8ad48f33112c3cc4bab890a2b5a588c99d162125ce4b98aca939f18945d589ce97bb0a945eccdf90fdd0a9667282a505ba2f644dc86138ef2339415282dd1a7a079617181e4850f0a1c3094bdb8636144a5eccd45159e087c5ebc3dd0c4d2f560ef856c968f1c645a34bd38e32145a5a3c83b168d2f4637887b091c31c741f746c391c21b0a5a2c015001a29245a24bc18d0e2cb2434c869106d2b7e18c8ade97532f0456b48e1975223820fdc1fb14a92f3e56b858d0896081c5a04bcd8b222f2e2428687179311742be4bc794aa27244b78606859b10ac16681f6977b2ef4568483595a2108c41a4bc5858611124b8cad7140e2e744b84bc3812211025e0c45d170d10fe56785ad087d2efe0a08ba2977b108c31c4b4d86ee2d325d5c77914fd12162428b5506cd2d4e56a8bab16aa2d4a5ddc5210a562b823bac7750c052e362118b85171a1aea5dcc883148622fa3e1c8830f851a5656883d30d29190631f864112de38625dbc63514861c643538bb5934621f44ac88e097670b8c2f94bb1919a28c25d7c3590b4d24e61ad8938930b1fe44c24bad8e3a23e2489c91315a92eae5d58ad492270d544894bab8a6e0d544fe4a679596267441d8af10dc218d445488a70cee29045a381a888df11bc4af8a6703552ea609788ea970f2b5c2d683cc8c732b440488591170d132e2658ad508a6115431c44cb89962b2c05f8ac88997132c5d249738c6a25ca08dc11b011a035a267c42300861a22265c2af055613d2086c10d0996133c3ce4ba7959620ec3704ba59156193a583cad5160d2e8e10383f2974314f40e086c0973f22ac44f8b89808602ba1dac8e111da08841da8b88968f18d4521834e95bb2b2419a8add035518561618614961f086c10e835e85e70bcc566484390862a9c569484d909a0c841bf46e3813e1b8a576c2dd054a33921ecc3d915a11e66103879887970f2c5a34a4195da2b2a44bc8c7112d168e2d18ad693fb2c3c56a4587884e161a1a3c34715ad15c652089fc879b2b5c1e68570970b0f4c5c245d386a6174a5a9cb5315a92e661028aac86c30d8438146c18d8239ba5cac01d003207d25c3cb8715a11dd63ba8acc972722ac34b4b8d86261a8a360ce710fe21b025c5c17f15992e262f18380906b2b4418f8834970f0c4c2e04281866a0a043ce4b8190262e044074b85810e175a2e9c32b0ba52dfe0478a448d0f1a1c5664b6d95a6290c45d4b47968e28c2371c99907090a361398275051a0efc1e381aa8d0f2db456d85670ad22b2434387d50dc61ba6564804311560cdc37486908dc71b8c5b7c6a316af2ab456746e395922db456d87d51592010c2b486e30a9a0b0c4c886e316ae2b240218b6f16ef0b0c2b4854d0fea06ac0578b73884a0a0a5b7c6e315920b0c5b68adb0ace15342b4801d0d0e016602c87d50312)) (q (ReplayFast.packedGroup 6 0x3a0c2948df90e9e2f746b7868f19ee31c45f78bdf14fe2f8c70689150ba639145668c5f031628d46a28acb0e0e0b8c5d886f9184220142b38acf0a3e339437b85ed0f32240c55243e99cb60fa41fb8ec3159a3a0c2e98e451bf21d3c5ee8d6f0d1e33dc6388bef17be29fc5f185290a3e383448a8ce515b228d4614880515961c1c7418d6f1c1a33dc5f78bdf14fe245456c8a350a3e1b3c4038d45159e317c1718bb10df21bdc73187fd07f61f9e5838b4e87d326640318acd008614a456a87cf07d11ea65dc8a2887ef018c566852907ee2b523cccae91549018e294874f068e018c294851f159a174c7228e0d18be2b4c1cd8ed51d863a0c6fc874f17ba35bc3478cf718e22fbc5ef8a7f17c62b3c72d8a2b100a198448a8acb0e0e35140c582e3146a2ec436786f9100e2574636860b15e6304c77486ef0ffa398c37b8ce480c71d3c294834700c51bde51b8c511835018e56580631c1a37e43a78d6f0d1e33dc6388bef17be29fc48a87070a52147c5678ad30b5a3b5456685d31c8a351403e8ce515b228d437b85651d06317c6478bb10df237e43a78bdd1ade1a3c67b8bef17be29fc5f18c2919ca1c1c6a28acf10de396c08d8a870b0d1bde565806315a61aee1dc8ace80c726645678ad30b5a2b5422e8acd0a5201f43a78567113215442b78c5b059a224c486883900c6185e455897480c7305c27e8c950362018c02e805b135a14ac56082310636057c14082668ba701f429483e51359161e60d811a8a532b443a78c23159a2b445a18aca88e32b542348470823717b44038505023631fc61b43f98cc631da03ecacf15aa01f441a868f07f22b2c29443f9906a01f434783f90a53289c62743f980fa20d45968acd0a5220d4566807d165a0fe4228839786aa0a0c1cb867d072a1fa21cbc74f076e1ee41418b81037e19f441f809f072e301a1fcc07d0d1e0fe453343fb9882310c6188617185a31b45898ee5116e1bba1fcc3fb07f22b5c566852980861144161850d17321aaa1fdcacd106a01f41fc8ad707ef010c34c83b717720b3c0d481b1169e114442a83f715d50fe603e8835059e2b3402183e98f1a2ca42288a7d17822ee43d5835d0fae0fa42388855036230240d1407d80fa2b521e5c74f0d1e33dc565870718e235bc1e58b95185607d203ecad3179e2b4c03e852d06aa1d3c22483f91596174c4168acd17321a8a1fcc78d16b901f656a807d179e2b4a1fbca6318c10d1e5098bf30f821c64514411b8d9e201c4ae86f70cca398c6188a3715e630744678c2d131e31b203ec68f19ee20d403e8acd068e046c6728bb31d860794722851f1cb637e43a78bdd1ade2f7c53f8be31c1a245451a8c2915a60e6c76a83f18d9e0c0c3308c3515e630cc636895d07b33a0c40343478e9e1e3408d85c9068e20d408d8acd00fa0b021a3cacb174e19ac33b8b4c859f262c14142c18e9e1e344868823103a20e453e854b008626646228a9706ba1f3c35d851906421efc1ec884d147a24f44a08a9b04722ce208dcad30d0e1e6203ec07d016b2cfc566407d959a1d3c05a8043084601f456688350e9e046c1fc87b3169d046e5a48539021901f6565883b142618d45db89790e3a1e2c3f387a9059e2e9408d807c816b2b54566804308461d3c05a8acb1076284c4d189790e3a1c644ba8b1f11561e2c3d981bd059e14a408d8ade816b325c56680b5021b1e243c587b8816b20d45698ad708ba1d3c05a835906b61a4c5a083fb169214e205acad7106a2b4c5c283470ba211742d685870086108c3d98b890fb20c4c1fb83f107f21a8c5d5821b0d261f544cf858f0e8e2b74160810f021a05542ba80b517760a041b4434795ae11744cb834707ee0cdc3d94c97959a133c5d28acb0e9e243441a8b4907f20d743d94c499cc630dc1fa8902976f2edc5094c2394261c644d1883b0c6a1ee4072878b0d7a290461188148def1bdc4ae8ee5189231da03ec07d0fa132266448ad4992b2b5429084fc8e9f2b3456a80430e9d23b64ce86351486220c4ac88ec90d321a40d4436393860d8a649c89919230c545d74a9d946e044c54e4c8f98e20b8e1718ce495df2b2c4d18aee991b147c2f64b2996522b5a644c45109e92a1e51b8a87095d2a765878a37153a24c2641cc6d162631fc3774c379cc630dc4038c818a0a1ff43318a8d18ed31fe3f68ec28ae3266c2b84bb993322ee263ece0d18d231ac63dc51b0df131e66018c1a9843147c3254b0f9c1a308237bc95d0cca30c45798c2d18da2c4c77386f7161e1bba63bcc6d185e311a639c6ef16250bce69782f296273bbc5894c2f9dda30ba636ceed162530c677a8c30986b3bd461a460b9dea182a635cafb0c9131a65f386488c972f9c3254c6790720ae44084c4d989a2b52632cc55164521363a1884c98c70c1c61f4c618d46158262ec62d11c526166028984982f2b543518bd08a0f305c283484d909a16c262dc8a713f5314662884ae975b2eb45968ad2975b14b45d64c1798b6282251acac7182a307c0898a35182d0b8e1718d4c98b7307c51a4c59954a30da62bc4cb121d240e7618ef518723a0c4814c5398a62b5262ac35506360eb41c34c538a5a23e21dcc3b915ad2a7660f8a9c98a3307c0898a34989f2d1c58f49a5934a15c2610cc211c9d28be5178c3c989b2eec2b542f3976233941794c499876) (ReplayFast.packedGroup 6 0x16242c686f50f7e10c44a889550ede0bcc3f682c30a3e2fb43d48a2b19ee3a0c769811b0f2e35bc02d8ce50bd5207631880a50e350bce6b7805b18be0bca2c4c06306aa016c162c98b130e19f4162895f15920eb41d883f70516010c16185830b1215b438f808b05b6293c0d54809951a199464185d28f2f1e5c60147ed982a1e5a3efc8d711ba25d23ecc31b098612423e5c5d100b61634108813f07e62e2c63284f110b20f6a0d2c05b159a2b542288ac9034e06923d4cbe30f2f2aec6fc471b9576144a0fac1f510111c4656480850ada0daa37bc51f15551bd60a382c310ae2cea2b6c4250a3112be5698a43095e210c4cc89a511061f0c4a586e50ada1a5632986c312a60a04316885110620cec14143db95920f6c2e585d10fde016c349c68715a2108c2c8831f184a1a540d1839f169e2e2a309cac90846016c222c09115760b0c5bf844504be22ac529411b823628dc60f8c1d0de50f6e2ea8abb1bf238346b7805b0c2629fc48a8d2f07ba35143cb8c631592147c7698ad31d062b3467281e50586172437c86f518421a4c722827d19ee2ecc54e8c8d100e396c1ed469380b62b3416182070b9617440488b431786108c358869314cd1bd61038beb1832391460f8c1d109d19ae37c8a371cc61ff42ef8a8d0cd6199463f8c730ba517265678d45181d13a6103858d0b92141c58484e88de7081c60844e989d206aa366cacd058604ec3e541a5959a0694286456d8dd6220c5088b6d0ada1c02358c99915921f7c08c811f159e081c5e281ab0d372e7c4ba4693959a0b0c0bf804317a91a1e008801705c5030e0618ac88ba71a1c2e98c348d1f1bdc56743db8bbe0f6c624428182da0a020c2c043030918c66308ad4876b0e5c56b40b5816a31f2162c5cb0589018e17680628193032456a417386b22152064c8a90192290c318883b0e362fdc4fc83b506aa05ca1dac3b5131627821dac631134e0ed2064c63114861c6c41d816f0182032447686cd0de51a1e5798c3307b630b208dc3db023519ae1ed818a8ba70f6c61845c987b60ee2294c3db1751141e1ed8bce899f0f6c2d144af86da0f6e1ed8ad488df147c3fe40c385720214061858e87f7396c1f1c51f146506161b281850fb50f6e1ed8ace872b016c1038acd0d362e7c1ca43db87c6039c1ed8ad3148626ec1a3899915ca15c430e8ad114e6095c5a18acc86c7108c161836287ef081c1d983ad07290f6e3f783e315a60f6c1ae8ac90522016c2c6820708a21a1c07386e31332224c3e7837719122c1c3528c09016f319c407882509de20fc3dc847d03620c540d1839f00ee02dc5c543db8996083c34383db056e2b321f1c3e30d0e19ea02dc05b15910f8e12f8893114e0ddc343845d1156227c64a83f70d4a2b2402d8291040e163458383e309ea20bc2958c0907ca0e7c16683e983460fa4042809d10e2093a1fbc45d0d0e0fc65c9825e87d32b2c41d8973101e0e5c3d0895887cb2b9c5c543e388ba1a1c1ac889919262c1c2548bca87b70a8c34383cb959e0b845658ba519110e7e1018b34872f1e7c5e943958fc20b0c5df806486c72dfc23743478d32224c55142e395a20cc45de42cd95921d3a160c2b918ad0a064a8833d127624fc44b8c5c84fb1a3c56441f58e3a2bda0dccacd008606e20d3c58d1689069656682c300861aaa09aca090226141a02dc99900b614d205ac52518d5018e2e885331665016e0318ad506aa2f6c05a805b15ae1d3c09a8bc1159e281c46d880d10861bd436f8ad30736351476a8bad0a3e29f472d878d17ba37e46b78a1318be3a0c0f28c8f17be29fc5f185d31c8a28ac56680431762305436788070bbe198461a8af3186631b44ae88931d862ce40df865b1282213209acad70f1a19ec4b88ad2816b018c56880b480c704d47618acd00c62b4428f8e451c1a396c02d8ad70e9e1e345ee8df90d1e33dc6b7897115a63b540f2839b19ca2f7c5d98a7f17c624545158a3507e104d6566806315a2016c56b874f0f1a2b542e482c106c62b2c335886880c7133c5a7405b80b61d3c0318acd167e0d1c568407d87ca1eca02dc1a71d86018c56a8acd06aa2f6c03e8acf1596016c2e585d116aa159409a8e4515a23a0c2b38df90e9e2f746b7868f18e22fbc5ef8a7f17c61c1c0218d451cb6147c515880519ca069462f83ca834b339428f8c150d9e201c4818e6318f2317c0d28710834f01f456a8063159e2b34565805b0b9617445aa8565026a2b441cb81a6834b1d3c3478cf71ade06920d3c7ed00c62b54566835517b601f45678acb00b6172c2e88b550aca04d47228ad11d06159c6fc874f17ba35bc3478cf718e22fbc5ef8a7f17c61c1c6a28ad31daa314c72d851f1456317c6478bb1182a30dc63c8ce5034b12bc6848b9503ea069c0d288c4826b0d84021835507a6108c1e887b306621f6435183e307b60ebc1d8827d026a104202dc07d00c62b2c56a8acd06c22b3c1aa847106622b442288bdb15f2238458385230a6626b405286a30d261f5402e805b05c601f43c6855d0aa21ac455482cd04620a04602418b982a062a171c5330a461144565836100860d541cf839505c602941c082db0d2627643e942e387520e9c1cf87c7014a0174351418b8df21b3c51b88071cc63202031c5290d1e018c521818b0c6a2d1c5da87a883170fdc761807d07d2)))) (q (q (ReplayFast.packedGroup 6 0x59c20245eb90522b242f540d98122036246ec2b9059620423b8c96912da06b225dc77115c512d625d8b1b09690a266ac82891ab5234e722891b1c8d2316389879f102122de45181a88e1b228c4bb434f8e1a0d3a44cc94b16d22512082c105159520663878818912f19dc348489188a20db2444c52f09e51b4e26e8ae08d971c4c36986ca89e713cc56a410795960b840834881913e25f2438cee51dce286450d81ac90d32b2c429c2e9020d21360838aca909706b4433893690472674348410195962c14080457388a215ca404ca0d14162b8a3f4ca0315a51f9635a8b610d6d14ee56989ff173a280a0b1c53b02c51f6638788310ec61d6a3e5c7630ece2b8a3ddc8eb16ca23a23bec99912911dde3a98b790ea91dd647888f315c51c8e3928b790e451d3e5478a9715c509fe6ac827f1ab5076e0ae852f03b50ce619c8ad084df2b4c1a4826e8e2320ec409445788a2115c1378ad68e0b121c2478095098606aa366c6230eca1cb2364c15d09611b16567815104d91aae3bb877d06791a464a48b91128d1a3e54c894283f307e451f8a95157d1a2e4728b8f11d10ffe53e8a8107fd0376564809105720372340ca9915ad19f64ca899b15c518362d78ace8673183449983388cd72b3c2d6864d813a098a323c6f1138e1b2a31dc75d16ea1d5a30ccb310f7515e65458a7d0af1184e04e8ace8c1b2b4449780071265058656281608c031d745b2875a8bff1bac3ad45f98ec21b6439545f782022b2a2fac08700fd06de0db872c8be332a458a8caa80172af400545ef956e002a2e9cab50015171e557800a8b87292c00545bd936e002a2b6c9b50015150e4d8800a8a5326bc00540079122001a283c889000d000e429800289d3212c00544cf8e0a001a257c6c9000511c6362800288871a2c003443d8d02001a1f1c64d00050e56323800686a318ec003434d8c32000a002c0070c1a0012000c0030c0200021a5c0030bfe0002004c0090bf2002a1a2c0090bee002a1a1c0090bea002a1a0c0090be2002a185c0090bde002a182c5c700110bfe2e1800885ef16f400442dd8a860022166c44300110a9621e8008850f0d44002427d869a001210fc34b000907961a2800483970d0c00241bd868200120ddc30b000106e61828000834b0bfc000417585ee00220b4c1750009059e0b4800482cb059c002412982ca0012093c1290001046e0938000815702ac00240a7814e001203cc079000101ce039800080c30184002405f80be0012018c031000100b60168000805700ac000402980520002013c027000100960128000802700040098002801f0004007800280b7016c55d8ac915aa2b3408d8043028e0b0c5b981730d4606ea08dcac9159a010c1618085026a06c458f8b730186046a09acacb0ada0a0a02dcacf15922b44566859d01221bd402d411b876a06e40de811b159e081c56a813515920a447068355159618d44ce81a5174e2b4c04f845d0a5a16b456684fd12f61fa42e8867d0fbe0a344c241bd9c1a06f20dcc27d15922b3409a81b90b222b3c1038612837304d428f8e5b00b634bc08d8c6f050e0b7410f87ef1bf21de44dc874f1ade29fc5f181e517c202d456682c315aa1b34722858d08e2072c0a381a703ea299c0dc83370fca144a0e5ce83026a07943f78df9182a1bdc403851f1cb6016c5698ed5159219ac60f8c1d09d22b3a09acad10b22046c5658ad51592108c09a82a503ea072c564805b15a2164456a87ef159a0d8c56742a595e2299c5678394826b2b245688ad515a62b3c1038bcd026a14a20e5c11b1596267430b41a582362b2c41d87ef034a032631a8aef0d322d1c0648c27035106f65a98acc8237046c56a8ac9159a1b34161804302fe0a940de81cb13fa2d5430f411b95921fbc08d8ad108461a1c56a82cd07b72b3c5c281a3066e00e434442cd95aa1b3208dcacd00860b0c56a86cd02362674152897b08e22252152cad511561c4419b41f5840e2b3a08dc11b1ade0b3208dc11b159904d63f78ad50522108c61287cb0661046e02d87ef168639140f28df91a5e2bb4638877914fe30541528be315a2147c61481f5159e046c70683dd18be1c1c0d283f503ca1fbc6fc86f919ca016c6978cf715da1de453f8c150a3e3a0c72d86f7100e14146a2868f0eea0f8c4988663026a0f6a0fac1f5183a016c3f78b4315a239140f28df91a5e2bb43bc8a7f182a0a945f1851f18523a0c76a84af15aa006c00c87ef008610445b944af9c1a1be451b8c59100e14141fd880883eb2b3c56a8b4315a2046c0fa845d00b60b0c2c681470fb21bca1edc5d30cde28bc63641f595aa06941ed845103ea12ba238c04300b60b0c56a81a70d5507960f28acf15aa11c45658ac912422b32238c5071592079456682b900861dbc56a85d5041e0adc021899d08e203d607a86fb0f9d11c65678ad50baa083c15b82d5030e010c148818508ba06042678393989a234c2108690830b2b542ea82c100862b4c53383551102244c23884670f2e109433e8691072606123cbc99d12f51dbe56885eb81221626211858e83cb35bc02d8d2f03c9141e02d8d2f05e607962e481e485e7132c6b7411b80b6081c30a8e451cb62b541aa805b0b1a11440d383f7023614b440e850682372b54565805b1a5e31c414382dd0ef224846b78a7f0e0e2d4c0d282070c2a) (q (ReplayFast.packedGroup 6 0x8a41738e168f1f1784114878f1af125062f08940858f178416342b58452178415a42438bc2090a280c2290d8e17842808e5e85f31784363822905f1278611485e10d8e27822fac5e1045217d2365c5e104521b2a180c2290bc21b1c1808e3a927f08a42f0893e9207178411489028c4308a42f0878f1ae517a62f082290bd1176e2f082290bb50c8e2f08229064508962f082290449179e095862085671784363822913fd064615985e6831b06340c881a2964b2b4c58dc15d0ab52c560cc819b034521f62b08b2509f9085643e8214960b1cb45b8872695f300e41c04af795a202442ce83fc8ebb20ec3ae416b92aa05ac4a343e1845217842ed899f07c11cde0c3873695db10944be4a4b87021c7a37ec9991301024e048809308091846452860f930e25da129c08b04ea094a2f2c1470bc903665648043084603622f2c04303890eee1598edf0dfa297c30885e506f70dec30783bb15ed04ae2f08a4b15f233dc39a8aed02552be64a0812a95ef3d2c12d4aed858e090a35ac52d0961141e20f842715c1001e003850712950d4635a83510a212bae19585a6807700ec2c04ae7850e2b7e20c81aa95bb1d8437587548aff15fc2be45f98ec21b642fc8b5f0e592b663b081ac90b7216c2df422598be08923bdcd090ef6342a030c5b500c2163a566c33d11321a4443c867103592b1633b81a890bf16342be47719cde1dc4738416d82da10f42cb4217828e123210ac85f0b7d083610a82170345082e105820d034516ce54c85b315a512fe26084be957f39ec745432d865a169a25fc4bf15c1212e69b8d4c86732b4419c833d0cbe212a55ecad7041e2ade2c88540956b2b540c9853709e52ac629184fc955f0c540d14901920a24045714aa98a2a13da54fc1a90d4e088254ac8210e1e206a534c58b14d1048e092812315c120564078b7b10292a2e51e87670ead2a1e20b84cd072a1a72540c7150e2606a2226c44f089a068a0bdc13b02f6164a509cad110da284a2cfc59f0b16152a53bc1a3122604ca538c83f05be2052534c59f0a89076e22981da81b32b2416180d894cb0b641758ae094c70c4c2d34317862e169a519c83f05be203a517c315034604f422d821b02ae164a0eec1dd03c206aa25ac4b515a528a601c81950b01284e5688987080928163878821102d280e04685b494033b1476b49ff8a0239924fcce4b1cc927861738e109387357c6bc45f58bea35222f4c5e91a490ad615a8d00927f0ad467d4937926e28cc73a49378a0228bc73045018a0228a472645018602284c71e430185f2281471442f985ce280c70942e78a020b9c17c83011b8914062808dfe85cf240c1738a011b15240e3c789ff1ae91e3e36589f91ac11b2e2fa89e11a9517d62fa893f1a6917d62f489371a4d17a62ed89031a21176e15a878f19f910e60d88013066217d215ac323056a33aa219c193032e25ca019c00f001a06bc0288365006510764d4843287af06cc4e1879f0d950a6e21c841c83ff176c0ff4225844a31d414d83d6864708942f4832294bf3b8c7794a539cda3a02526ce6b1d0104ae0958d1c949704ac68d4243848634124a0c2431a0504ae121812b1a0d0b1e1638cec8487292c4a0824294970b1c6784a35858e33ba2f3cefb0bcd28ce72e8a2f9c9228a671c8a139c4a28167078a039bf614062808301860228066b889ff9aba27e66a389e19a6224fe69189379a1a240e67c878f856a339a2f4cc8b05350ad62f482b5127e3362163c2c7127e337214dc29b127e336a36bc9c30dae1e3c2af447f84ea11fa186c1b5070e08b4481830c8977254c4a784bb067923c62c685a114c916be2d685af08e62b4a134c269159d19660d8809d11e104ce0d9818f02ae04ca32ac1b10cb2195232ec1b10cba1952486c761126d102e4868ad682a32b3c0a8840a8c8f2a645698a9f0d922b3a22bc44908ad04160d986468203040408244b189622b4a4dbc1ed149926d65008ad2936307bc558489b83a2226a4d0ca0515a524d649a8ad083f326840fc416182be05821fec3fd15a110062008ad0880f101c568444783d6111a385c1cd0e1501fe0d8807e896712cc56944b7896e2b4a0bcc1cd02f101b60e0806c84cb099456749af94d22b5a35ac6b515951ade35b8aca935b080417082b08d1f0cb4195868f15a513e656a861709f1267e68487691a15076e22a81a280af015c02f81da8207040c56545ff8ec217fa4b5c63b02de1d940d6496792ce25ac571499b809206aa4cac24f162e094a4c7cd691a9a35124c5c98b130e0d541bf49739042204225cc15d097109ae567826b09ce12e403385bc89f714bc27d442988520a0a4b8c15b159d25b653b8a7115c525a619d897a92bf0c7c2ce8486867f0cfc56b49458636130c24545f1863e162c24342fb959e09c413542f182920fca120c451090d04ae120812b127e3382120ccf519e6090467185f08483090465982f105f6250666f893f99aa1c5c66b493d88921c1214ccd590532356a49dce1b1c5e38c45ff49378dd61d62499cee509ae3b9a131c15f013e098a497ca5f15ad09b61368ace8d5f2b2c41d86ae9227080c10281a2921b29e44dd8a68920706f40d548f3866a06ac01f80e291e3081403f48ed88a6121a2dec4c3098a06aa274c5bd09d2068457148e988d2119c0d14405925e2b42134c26304d2) (ReplayFast.packedGroup 6 0x2c922f2c2c30bc9085644e82148e6f1cdc56a48fd95ae29e44dd8a6089730d6c514446395a616b425c4439801a10e21a9c46306a5129e47e84a7120e28d21f5c4e107d521f643e8ad48bf727fc2fd4a0394062b2255fc15f04da0b845674a57953226ba45bc35503ee22da230c45f08c2068a239c2fd06662b4c553847294a32b5c474854094432b5c2ea8540941729e456b49b595aa0cdc27a49718c6a1d4a001c1a90006252a029c0530b01259e564803901bd24d618b81a2916f1c7c1c348a58eca1d6237fc2190dfd223e107886d8572093a22cc45908b6068a414c3c507922b822a4c5490baa2b52081cacb02062bf442645498aca15242a9870f10da21fc41484ef159d21fe0108019102620fc134809b159d21b6565886c8f5701bc3d5486d8aca15243878acf09de20a438846b38042006456787e101361aca404ca211dcd1f960108019159e0b8413447db8eca2b623d5c0750156093c41487aa8aeb027c2ba47bd8cee1df2281cabf0a050f2671083c91c450f1671183c51c411ed63bd87408f57204c6024755914a22da386cec31d8d1b4e0888ac88c2312fc08c811f0b790c8e13e81aa85131674048825483c32b2462f8322807b00f40f081c484ff0a2413f8ae08be32b2405f80dc8aeb02e42b1c275159d079625881e50ae9150e3758a430eaa2df43ac435387a20c4c1a98aea89bb066c006835b00721f6a16bc31b06b60b5a26bc377101d131e2ce831d1279111e4c386110e1a06a2220c2010881106e3f28aca88172a6420542cb935214d20f7c13b038901de16582b90e2101267728ee712661b4a005c5670ad2158c2a685d10b961754024800b159201dc0f743eb898e137c56981ab14320faa0f7c1ef0f1a223c3d58acf027e090424683f30636135c26e827103562b8401f84210786047c223838107ff26a430b41ef827e090424685f10636131c2708ad103562b4c0e08a19142a286c50b81ad0a7220845bc87bf102a209c40f883d12ce0cec1ff4077827e2b2400585d50a9a158c2ab8569083614e44108b7901221efc5688815103e209c41e854310422de4048883f15a206cc03b84e7013e07bc3dc4543967e2b4c5058a0d101225a419d854308611eae3e4870d12ee22941bb465d966e100a29dc5370ce91396569852f09610f1e569852f0ae9002e0058ac8860b027c4a1400b827e002c52e81b30baa15342ab8569078e01dc3dc853916fe20545bc883f0f7e0c1427343c78ac615a42c9815f167e0d7456985610a2a220c29d4305813e14fa0f7c1bf0cba2de2005cac903de266400541ef8f7a1ed402485d50b9617442a685630ad2159c09f8b7f07e60c140f78593167e057c5698b410f5626d443f837683df13c40f78b72860b0c145bf89870e1a0ddc5358b410e2e121c408886d01262de2182cad1080e2c0420041ef870e08b423f8ace801717542a6856900160c145bf400b83661ed400587a109c9002e2ea87bd14d614d44bd842512ea22ac2a6856906360c7c0d58ad1007e0e041e383c3027e24d42ea897b102a25d445585cb0ba2002c1388ace80172b840f7800b1062149c567493596fe0fca447c78d06091ef602485d50b9617442a685630ad2159c52b8a51111e29f409f83f314de205441e8831159e1ef445584f112ee164c59f833b02be24d456947bd8506149e1388277084a261c19d81ed15c2149c1e187bc926b28ec4d0488f95a210a4568809108051ed60d9888e86970d2c06089348e132b4c2dc8b7513690c1609b8ace80930d7402441278e1207040d54049850617542b4813f16fe012456885cb0ba21534212898715920fcc0938305159e1ed413881ab007e0e0416683c715c124d64108a8110211ed6567854d0ad204dc56447a58642090209bc13704e60fca244c03f0df50ffe49a832105f50fae0e081ac824f02c413e85128093049c27584ed16a215342b185570ad2159c1f5812709d62d442ea8b651592108c0248423003a006c19a8b71036614e420740499596267429a838100922dc45a443eb88362b2421183eb07fe12243da8971026e164a244c1ab091202c40e58287091e1eb411143eb87d606ac13e87a50fdd2e6618f847c972b29ec53547b5827217c220dc1b3081f1e843dc412796a217542e585d10a9a158c2ab8569024e2d3a1f5c1370b26059c12643e782761ed217dc13f090d0b4e564803f0846037a168c03f0537108c3444127971e049c0bac78d12e5049e0ba88290496049c2b0417582ea060c2b041758ac214e4567870f102620fc52d8077024e05d439984e704960c14139809f173214e452d840f003a070438780090fde0bec1f585f105a2178c1698b0505361d841f3841a87d70f1c1f5440f95c2103c5ca4b998356104c5cac999128d2e3e38b856087d70e041f5838296ff1e345bdc8210a712de6165824a85f70f1c211803f070105d63c68acf05f609c40ba824e96e320a406b8b65807e2b225aec2e9159d2d263878710968b00fc0d54489823606ac0588287091225c608d8a7b0f1a2d0453589bb15a625c25a0ca9915a62cfe3c18ace829704dc0a58592814f17dc05380fc96772b5c2d9854a80d3163c03480da87ff0c7c1ff4b35850e06aa3cdc83b152915ce56b858b0ae50c8e11283230f352cce08086fb166310944d4897e946b07340d649ff8bc228d2173c5e10d8e))) (q (q (ReplayFast.packedGroup 6 0x10f2125c085049524de49b8ee68a8316342a04325864a169a04bc0890cb1020e04b80828b732b4c3bf85b9154e098a310c6210a151b6e36d8ee4979b201473d8bcc80cf139c033855a93d727ac3024bf3907e0b84407478f9ac6270a281ce690a05181619e869d0c0a06b2177c78f05dd2fbe2c58331132d1bb62c686ec9527274c2fe4a19813e1df2483c005143121e62fa8a92883719dc20d460590f221ac44d43c3878606aa270c32f0a25137e483850a89573b94773887109c2137c255427f8a1609fc3024bed9c1a3852483c9d70c09049664381251909047608e861091df3b944778ee68947051c48344938946124c2454bdf81160cba5eec98705052cae59582648db71b6c7734bd5907625c24ebc9d30c05181e30384a713ad2f4e7018e1497831f347908bc08107020c03f4bcd900e2f2e33087cd17833b74776837b8f260dea2cdc59b15c12efe22c885e977b16340a38459090d240e481850a8db7137c27081aa89731d8436d8728809f013c05e84b8806700e40194b638f4e23ca4d6c0bf057226b217dc58d05f5283e2d28a0e943303ac19e867110451d0e4aa8742942f163423e4a15819a13ba4e8c09b0355240631a834e8b2704fc2c948739c422404711485b90e6216a4d5c333060925ae2ff81ad0c5225aa4b2c87911311b663b086d90e59258667b893f12c10886319822092c3274c4cf454f9356153a149c27104d904ee09d885882f335641498d5a82ab05540bc457f8b4a15fa2b7c56f13ad24de50a8a1715c523ae4738b6311d51e1644285a68d8f28640d645e18a661c7a271c5a114f2121a114ce37189625843c284e30d8e08a42f089371d090eee4b283ba87c3258462583e085cf2584625878505cd1e3e62589610f1d0ad662582b48a0338dc62589610f0a140217ccc4b12c20be22b7cc4b12c215ba2facc4b12c217d2365cc4b12c21b2a49fcc4b127d240e62589611205188662589610c4117a662589610bd1179e4b085e68257258409589d0856738dc4b08c4b0f0a0aca5dbcaa712852ece56986eb14221dfa428c209043214e2304c62d10a104f609e8592829b05342c9430192c238dc62582f90c1225bc180437b92ca1e541bd4bad807e035a5cec3210a2512ee25d868594f21a12147c28f15c1270e4e182ee90172b5c53d880a962f04fc2694a69850e028c0d5498f9aa6263a14bc58b15ae16845348b9d0a950a4e14b82930355122e2478b1709152e7e3f08994972320ec56545e38bc60dfa4d0c42313412d0618f8240967713bc4964b2f863e162c24749e1863e0e1a4d0c03f0711251e0ed8b1509e9251633786728fc734bc1ee8d370fc5241e2c6825084a7051c12948a588a2163410b42538586094a2edcc4b159631c438385da912b16fc0d44801827e04ca3fac7e104d907860f08c4a8af720f457145738b1611442b98b2f0af51fa63ce81008f5b1e243c581a88f570514126479b95aa114443e41238f3a048c26645b18f7e02442d843c187821eea3bfc7e9172226823b5c31b128a2c5c24746d583560c7438244a79c42129c711406f8b8201bc20342f98f0a0be22b7c78513c10c063c28300880b2b4453e840480f316844d7407380e601e427344bd82ba12f2262c145098a1232269c59d049512ee2d08a7b0495124631688a488ff18342d685ba887b1bac3b5875a87d734243bf8d0a82df18d441d816e824f134c09342ab92aa10f44a442238c5a241c47141bb9dca3b9c50d83ea81532b240da81bb015202941e889990aa22b44440870f11262d7c4bd84251312260c44a822310422a54418883d1002011415586dd160a1d843b287670e6212ec3a786d5128e19b435f42ab88fa070c3cd422387a22b4405480a51102144c00b8b41036a06ec05481b9014a0f443878b5f11ba26644bd842511262b444408ad50aba15442b78567002a26d427e822d03ee0aac56787ab08fa29e43d68ad30a5616f423f82230e7626541788b9e855708b4387880f05561fd423e8a790f5a2b4c2de8491044605240a2815f03561b5430081d116752e7e0af809f0f7e14fc36a479b8ace06ec0548ad50d4a02942a8824107a2266456884251312260c1bf879b10561d843b287670e9e1afa440c98711012dd640f882715c52d7e44983768f3702a40528ad50aa209040a4872d0e5606dc5af88548cfb18b43b2875689a31d8c3b3867c82cf1e343cd412789a2049a06acacf05c20bf40b384e681a7034c06a837e96e309045b2c095091d2cde43c85b88d6b1ad456947f382be0f5a3d5cacf0aba15442b787ab15911f9604d87e48f5709d43c3808b0f561fcc1278b3715952d0605481bb0ace1a5a272cad302ba1392440c999110120ae0a4882b0ec606da59fc09b02052cee3ed86558cda1952432cac902121ffa3c3c2750116223a121c78710ca090c68b43eb9dca0fac77346d58d061b5259bc70f00ed2c9628a84f296030244161824b10ad0c9e19385a68d932b4c2d686c8956f2b5c1988ab695fb1f5421c489191222b5a575c51f1ced2b663b086db0e550ac615c820f05610d3e521834e94c331bc112cc4b044904be1ca812f0d6d09ae1358ad29283250468b4787848634621e7c3cf1ce63a221e7c3cf0f0d06de2f181b68a2b145456a4a359592042c3ea80de90c714ec56a47a590c61e92514c5ad167522765678a990b66) (ReplayFast.packedGroup 6 0xba458480830716169a0e3c513075a0ecc1d783b103260824228858d0522218c41c8aff01a6204c567883f0fc22c2419781c7133a054c196868f0aea027c306826890c716341048817159d215e5b284868107020c0d1468f8b4e0cb434789430c1a0d9c0fa408394921f54041428b85161144604428b95fa17544b984510a6e20b457e85d510222bf42e585d10b1a013441c8ac910ae2aec289828b07e626540a28bde90af2b240ca8451009a159452485a70fde0e3c2894581817a160240bcb090a260ecc1d6806487630ec428941e7959e0ba410383b107660eb419787e102a216942d5871f0f3a079a400ca3b16e91f8e5248ab68f2f16440488423066210222a7caa10a9d1c0e2ea881285271c0c0d141c7959e081c04c87f90b5616945708a65057e0a4c08b81c703d11dee2d083f28e5b1f6c3af464d8fb61c9a2aac1e1182112be41c8554867329f419c447996ea1cb2236c09f161911ae19e8965035901361aa804c885b2a6449743eb8406200216cc1a312262002026c70f009a2b22056c21f0159052e174864c809b2b3c0a58ad705b22a64406831b062a0fac46d845508d611b44d7892f04122c241f987e1009a10b4565804f0faa0cd423c81a287d72b3c18a831b0a6e0fac40084af0a6e052c56b8acf05b22a64406831507d60c6c3ee899d12f61094591856110fa054c0d88085132a20e44628b1e895f2b2c02a82e9009e1f540d1809d10d2042c19a87e10d8911e604e8868885b220c54c8899122e1e5a1f5c2050fc50f1e3bd83eb0ca50b6656984490a6e2b3c21682d91596013c174805515a6057418a891310021f540d1809d10d20cd4139826c85b3052c56985370892205c18f8e450636052c56b899d12f610940f08e83157637e4567851f1cb614dc2578ad30892057423c8a7905b20f1c1048a28895f3b0c56984491e3e21f46a28d6f095d205e56b887d02e90b66240848316120fcc590429385b20a4a08fc119023e06aa056c0ad09651f8e0a98560895f0f7469789ff048634ec6a88d6714fe211c569839b1daa179c31382331dea12bc6718c110fc628c4700893b1c362acc31f8e670c8a294c5e6455590ae2de2257c17f11f1102e2058ad6885b087c056837086f32b8443a82bf049d0dc6569815d096d09ee13d871e84c3064c40b4153832a2fda0a5c35508a212bc5658ac9062a054c2578acb02960c54564804f149211442c6805504c20de418a84af15962b240278a4915fa154c1b88b5686f30d9c1b8805d01fa073c4314371862a2b2c564804f149211440d18801159d052e18a84af15962b24228815308a2218c57e84af15962b24228858d062a013c524814b04c20d9c18d8055031e068c02e88d682970c5456485cb0ba211442aa85530c1a052c0a9c7d502a5052e228814b02a7063c431414b88a20c54564831b009e052c1ba842d135214dc0d1892b010a020c2ec8231013e0afc4a1888311aa2b4c59884bf02a624b21b7c36f06e21bea1bac37506f21bea57ec4511809235e5658acf0ff221a408587e087172b2c1c58afd065d052e076833511ae068c0c782110295054e0a984b697df054c1e3428f87920a3a404c8091dc924ae44281a51286068c04f88d784261762257c4af1591079e15f81e6895f11441aa853709fa26741aa8537171e0c6c2c684af107e1754409853512f607d441c8821159e10942778b09125912be22884ae8e5f2dd439744af86aa1c3c25745b79072163a257c4af180915d64a1889912ae15d2257c99d0a6a25ec21284af0032006c49544af863626742ea897504c21f044548c1b11aa235c56782070fc22c6c2c68801062a218c1f98195028a068c0d581b117de13bc4ac860d11ba12bc23885b696372b3c2d68b1a983720843d68810982317ec607c99f14e9079e0f381e897df0d9c02e826884c311441304b3b9072035a2c9c5d5017e2fba130c537167609820acc18f042205642c94b3f9596042459f4b3b96762b2c2b485570ace2b3c359800b15922b2c5568315009e068a59dcb3b18131c5c4314b3b959230242ea85690a9a155c56785370fba26744bd882d062a0c6c2128195031e068c0428b3b0f1a303c41c8813107e05444968019013209a2607c42509de1e9c4964b3b884a2b3c51988dd08662cea604c355180b14dc27e4b3b82a22cea5fbc18f03452fbe0c982e5056108564e28214855f0abc40842459ac60bd2115c24504560d9a3fbc7f70355176e5648c5f0bb51dc622889b481d703ac3b8473791561cda4cbc09f0f8d0a3e14789308e8716344cb42ef9a8a0bba32fc65f0e85186e4248e1883070edc0d4413b830604ea298c6eb0b75143e11285f28733396c337425b9d923b6477787930732186c12d85310a1e0e6c774446f93f211ba4c9c04b00d923366978d370bfa2332365cd2f0c431b2c49889930c41087610e829895fb026c3e34a4f85b6293a4e0c021013609a214ccacf05d219aa147cd591ab60a6414741279dca049c773437b86123b741cd8eed14be0dea31ec6290ead1376009801515f9003e008800f09b908ce119863c928325044e042438486270217acd7d05e9251e4a38ad494d32fbc56b4a0f941e2b5a2b9c57315ad131e010801d098d00ce05e80328eff1dfc56941b7829206da43cc07514d1142e43c850a89b7136426d8334954f261c37e443d9062)) (q (ReplayFast.packedGroup 6 0x2b4453c818d036a15a40f3853f013e2c645728ad283cf17540c68815112606d40d4874907ad06f618a835917ba0a0c212847d0d6506360c685570ad21aca0c6cac9009e159c2b4800b03462d5a0b1c09f0c321fe20b0c3150481037e564809102c2058c0058ac90846013c0128a590ace15345aa80df0362068c19b83130b4e170444289990319037e0b1800b0fde2b2421180250a9a155c5aa80df02c62b24211802514ba15342b485d50e2a0d2c40888390f4e146401f84a50355037e1a4868315a600a418f80df0daa0d6401f8a3482c72b2404685570ad2058403a80ab0ff1058621185670a9a1b2a06fcb99070e08b44dd827d01632b4c0d585bd17dd01c6182884c806b39e43fd40258baa021c56480250a9a15a42ea803514b60244038824d16f501c62b18569159213742b385cb0ba22d540058337159e09cc146807100220c4c2d3879703961f844d0408195920c4c18c87d503560cd41694071866e2b2421187d50346259c01c833506320e2201acac9084615340128b410ace15a403883f30122111c5358a790b821dec189800b159e2b24139803480e31e345ca40599592108c2e08313006b175c20185c1034602c40d58035146900a618f8b70804b155c2b48411010206f4208807100b2159c2a68ac90122100401284011592104402c85670aae15a45678aad096a068c0f387ee804b108c2e080b115920cd421180910ace15342ab85690b9617445aa8acf096a2ab43ea81a301be16d40128029006a009c117823d020206ac3db82a5083a1acc20a843706f2058c0b085210ac112d62ab85690016046c03a87b688032b2404880710ace153420044a58aae2d5414381cb082612d454c87ae810304a404087b6837b104402c85d50e1e1c44564883916a201ac0de44118baa021e56587c10c9e22a43a34071810e01c20f3cac9017a0244211806b0072259c11781090f6e04a420841bd959e159c2ab8569155a068c005811b04ea1eda043c1bd16bd01c62ea88151722079c41c8ac90ace01c425280870bae2b3a252c05903462d4403541e78baa14e20dec87b114e16fc491836a80e317542b4800b011a1c3c4088821162d01ae56484230072146202cc06b00b20c4c0da854d0ad217542e585d106b220543c687a103ce2a04567881310722d441278ac9051a144a035cb550baa15a42ab854d0ace0164564883f0626005c00883590506169c21289870d1200fc1c381bd16fe2b3c584879704d202ac186405995920c4c2b3854d0d1901060208adb0ace15a4564805900d615342b4800b01160f9a02cc7d50dd22dbc564804115b61f5456480430ad201ac2a682c3132201ac2528ac900862ddc0358ac90586010456d85670a9a15a400c801d00160162020c4a500d62b6c2a685690baa2b2c5b384eb09da006400582831592010400e8425070201c404289a3034625d40d788a70e8f0ddc33cc83b102913b61418acb16ce13ac27684a500d62daa149c09107ce0a4a252c89f16b215a42a6806b15920b0c04887a71586159c4bb87c90f8a01d433c8b5a855f0d242ee81a880d717543c68a05133214d4564804315b620ec565883f16fa12945678ac90f1a155c2b4800b0506042404d842505fa01ac3a38821055d19e619a8adb001619e2309c09b09cd0a4e1af829289bb184c26e4899808a1462434c831107a0ab2431c15f0eb1187e297861e902f0b0c3f0806502820fca32ec14711d906364bd891b1295014e0c6805288032b4432e84008ef72b4403a865d0ef51f1e0af84e68ef701d403584008ee320e4104829d10211b2e18f840882ab06ac3f081548d1f07844ff891e8c1b02140a945f98e1e17e22bac78b0a7d14ee49b8ee489fb269c338894c88f32b2c6388707127d0b660ed82d881131c3c3e5847880ff0034198808900fd114e04f86ad01f9056e56781a31226056c2ad442d95ae10b21d7c883176d0eb63b88ad487232b5c2ea8abc85f334bc5678d4507ba0be21c5cc5f15922b2c63887070d950dee76a837b15a50dc60f089ff19fe29d42f989d3119a34bc17741c78412083c40a404d962a26b2001c355038e000c1b888db140d000e0e3804d00062b2c5ae837111b6114c224845515a62b245678acb15ae1f544408b3f1532144c197892f135e051413982090ef50dc65648371038e2b5c0018acb16ba015402688810a2626641c8899707090dc6567800315962d7402a804d0a6e2b4c55d8283084a2b24116838707220e3c3e38371013616f2070c08501c1000e0e38ad7009a14dc328899d159225ec4c5803907161c543898b8f11b611240ed8ad303622a644d7891700050e2e0e383ad08920e2c56943ad838e0e2c0e3804d15a61f745648513075a0ecc56787e115ae26744bd898b0072194429b83af1466111e3cf840e875f0ebc442832b122622744d543af8c8e1f0444988d511320ddc48b854a8717267456b87c111260e141bb867705150cb644f8aa685172b5c1a4842c838f071c56441e78f3e111a0e3c1c708a214ea0e3c28b021a071c565804d1576144c14582090b1a2b3c174881716120cbc59f80cd019e0dfa0e3c1c7157601341458537065a144c10484510b1a2b3c584832f0a9213f20e3cabb009a0a2c0f38abb009a0a2c38b81c7065b1e243c58b1e83cf043456580550a26063c0ca820908a216341488acf03ce) (ReplayFast.packedGroup 6 0xa961528ad68d1f1a3c567468d94f21ae2101c2030d190c261848ac886d316541b444eb89d62b4a1abc7b115a5014e1ab805282f7080c0bd491f813e1f0a37ec89f0df908361ac820c92232f64119c233048607860f089fe846704ac49d8d2f04662b3c48f89b90ef234f44888ad712462b5249dcd3b0c4a26e43bc49239256248a49bc22513fd24460f089ff181e059c62f89109257064c15c85d509961a82491c7c9124629844ff49238b2624843e48ce3058d08ce6b78233123f3514567812b17ad24465658c710e0e0ad2481ca2f177923c619a80e286532b4c224832891db220c2004491920e11aa03fca430921004e009807e87af1bc41eb48e5840e2c2231cca430cfa17fc0d645f78c72068a1f3c0910b220f9a038c5f7135201c21f3c21107cd116e22d82fa8147028c1f948dd93f22baa09ec6a30279040619b8696808f2b2c0d58335008e040242fc20710bd235e42a81a2919b002c59642df907e0b7c40a48c580062b4245ec41907f922c6010801905721f840458201132922be56580bf05c22cfa456cad706622af244ac8ab12f91c9602280430e490a260a287e1051113f672389f909f9134e04884d2820f2b2c05f8335020d104656a85d5082122262c88485890a002c5e448758baa0132433c8b1117a239220dc41b159521361a48ad6818f2e144744097818e025a423c84315320f32369cc870da63212382c31f0892215c382832f13412106265880e84f309e4567454d95aa2b5c228854c90330c6c0d5454f947e21042a747f5851a26523f2c7a10a7d1f365218ad28f9333dc3e2c99f0ba51e8e4b08602894b12943604087810e39ba194cad30652130c18747938b1a112c2e247858f462b2a2f9c1e10be5174e67f8a748b8f174c0be85c715c501e6048824f158601e23c1c9bb08591e062ce8b0889b7036c05784da82232b2408885b48ef71454297870f0ead1dce0c488f88e9320fc1324747907620623a1c76b0fc11cb64cc887b12851c6656b8219170d1c56387872c8e1b34bc1ee89028dd322ac1aa873e8d8b26244c187ca8d73168434285c081ef2b2c07b862b099a238a192c7e5159d05ee0ab817a86230c4419244c98a6616ac26446b795ae1e7c21646b391b610b43c045f58bea0f744e1468f84e61b12043c0871ce105960b281c48c232b4c27586eb16da123a0a6c3490c2104e609c814c8d1b04fc3c1437b8a0a0dea266c417099a0e540d646798d4a145a334c2090cf1197618a865c8ccf175440a465f83120d6c01d464d9596268c20b46458292051c39146298b42163420145318c521d9431d44eb943614c2062c9110ee613aa029c0c50072014a26dc06913360e0215ec4db0f3907de15e81f68c7f06a443d8894867f08243c6833e863b2b5c3418a7b0a8904f60d181db0279089e18e822707f9187e04f82668c272cac2734611953214845c1892e8bd30ea41d380fc8bc71fec27ec3991cf1110e56584fd0ce2110c35b45d7866e09322d9c84311222b3a20ac5ad08290da613b84d906d1169e32b86690a7d15062a08ad68af71c3c2ff843d0af515de1ee8ace8ad316344788ad68acf0d542f145639282342412182c719c62c9c68541fd8ed207f20cec7170339155e4568867115e19322a6c74315ad105620a8ad68a7b17a434740538022014a0c6c5e90319119630f8ad480ff084c03f43b186aa0ec20acc46502b1149e32f8ad088ab119410d8782820b1c640824453907e114a1f5c45507d5148652b8ad689db211473b8e790a3e391c33744eb947626da26ecad715aa2c0c2a28ad311b6222225bc9bb14ad12d65758844894b073429e44378fb6180220ec31b08f910562d98a29173624ba1a8c3510359104658a84f288072c0c56b44019532252a1ddca8118350c9e564806116790c3e5698577163a12da03ac0750156099208ec08d0b7a122a08bc611023a045c2de43098212280a128c20710ea0942088c51102221ae2182c70f15b10be63fa8ace854b29e42a2425b95aa063c234856a849b2b5422886968453266454c88830dc904a678f837b0612102c38683ba81bf39a452988050cc2199c57989db0f263bb476e87cd100e2a9473e408792b6258c57140818a2a1e6a005c5d50016021a02cc5010ce608a4020c51f1c8d009656787e103560fcc09487b6801717542b3854d0ad22dfc0128ad1088e14e441c8b51159e13bc3d3800b00b100962ea8d6f0082338c163824301be267c67b8cff14ea34f45bf8d2f0ef229fc14189871bf2211c62f81e10be6274c4668a311c0224ec0958625060e386c31f864515921c1c38785670a9a155c2b48e830b9617445aa8e5b1126147c12f835d0c923bd44538377102a145c46e883f106220f4638838b159e351417c851d07ba2ab427789c90602002c55c8e511cce398c73d8e77100e1fec2828309049a2b4c76a886f1dba297c12d86730cde3914012809100d6296404081a30f0a391c72289991592252c4ab8796849b2b3c4cc8a99070a1ebc04f89530a4e0bf2082c79f020908f6187832683cf06ac18d8704837b2b2401f810b01b506363478a3081bf037c5688b551592159c2a685570ad2013c0c687bf0506246456781e70bae068c22381bd11422b4c2728b19110a28620f3cacf05d2155c2b4800b02ae184a0c6c0df15a22d542a685570ad2063422381bd01be))))) (q (q (q (ReplayFast.packedGroup 6 0x9c5b98acf040e16342288ac9014e1bec1488273028a123426a82bd00f616ac3db4031808e2b3c103858d0fde066c016802700621c745678b8110262b24584883909b62dca076cacf1a8a0f7426f40df933e272c6b78acf1a8a3032068c8dd159d029e56486fb05ae0cd2023c19b01be1c744088ad7035e011c1bb88a70cfe2b5c0d7804706ee229c0138031159227ec568829a808f06bc56b819b06ee1c740188027005600b40c48ce3032a33dc06f8d6f058e1f24301877914fe21243c6871118e2143c4cf89cb1a5e18bc3208acf07ba35144eb89311c062f944c580471bf214745e38be9114e1e7c3d0820915963c7c5648c5f16660a6c369810b021239147288e6914a6029c0858acf035e2cc407980ed05ae0dfc13482f906422c740fd40a7814e27142ee86e3064203f41bf851301a60bb4068842b0fe9029e36d8ec31daa3bd405341fb855e2b4a053c9f909fa39f442283031795011e0d78ad703360ddc45180df0e3a1c44565802d0056204c41e883103f6037c56b871d0336204c41f878d0e222b3c104802d00560b2c05380fd06522d442ce87ab008e1b8c0944329865a2b420fdc2cb08a61cb44cc887b0dfa2a3c3dd898d0ee904a6569852d0651011e0238ac881bf037c56b844681bf066c6b7818919c60b1c0ca87c90c062084697877914fe248c69b899f19ee17cc3178641159200b4013871d0a2e2b2c638838b0e0e380c5f2898b01be04a462f88211a5e3c7c72d8783159e35141ee82e717d6399c52984d715a2147c77a832d1bf20c04337837b03f639444fc437b9cfa39dc1bd44d789ae2b221bdc3cf108a0dea094c5eb1c89037e013802d159200c43f58ac9005a009c06f84d71c89037e28f8e5b01be066c6b78189104234bc0ca8ce3058e1f2469b899f19ee17cc31786030ef229fc38e85170716380c5f28e4f1cc639dc45f8ec3033635bc0c48ce3058e06543e48603104234bc3bc8a7f124634dc4cf8cf70be618bc320871d0a2e0e2c7018be51316147c72d8649060621140948e830ff51fae5688b51053616dc212837289af2d4421185b681bf066c6b78189104234bc0ca8ce3058e1f2469b899f19ee17cc317871d0a2e0e2c701802d004e17ac0fd80df17d904a677a812881bf066c6b78189104234bc0ca8ce3058e1f2469b899f19ee17cc31786030ef229fc56b871d0a2e0e2c7018be51c8a1fac5638ad1124619044c58ac90056009c01881af1dea037c14580e509ae1b8c4de883f180d037e5688e451e3e2aec569839b1d8637e428e8bc71c9e3a0c06f49bd93320cb43e783808dab131436a446b8a6211aa0a5c14b159d0ce619c8ad0895f20842574781959602f402347438b3a02443c0814504e61d0a4d9c021003e006441c882100ca2b224d7c2c3028e00f60bf803c91bb2b24565870718be31c46b7899f19c6142c6a245f9904217e2369c6d30601218619b8b8a89fb237427e44bd8a5e12f233fc8610cfd26ae56789d105f1266e50e81ac93233b945128ee693172bec5ff8be6889b068c226813f12bd25ae4cf850f13ad1eae13987aa81bf3b5406f4963933e275a45fce7b1cce3002429ce45124e391a416cacb013a015419a80bb10a5014e02981a287071c7c1c147b190761c3c4b54759889214b41aa887c8e871dc412440e195920ae4070459b84ea16f43a145958b2a166a363c449091516ee56985bb09d61b1a11fc23f048e163a39dc3ed03cd1b0e4cc86c28d6b16942d5871e8c5f2a4c22fc9090f6210fe1ee8962873b29d439a822486a7275c39a85fa869b1674580432b88be0cac35a430f95a614b4187417195aa26ec56b839d0ba2172c2ea8b4f02e22fc404f89f113da266454d869f029e14d45b98acf102a1cec5648b8a825b04b45f8834d029e2dea096c9bb15ae2b542ea8bf1025a027c46d8acf0b5a0b8410c82fd047617121a6c17113e227b454d869e83432b54297825a82e3236c24f8b8d159e26ec56b820713762b5c56a8bf1013e04b42ea814f17f6203c41f821b102205c44f989ef13da236c58c883d17fa0d3456487af0506097c46c817d03421d6457a8ad106a60cc43ea80270bd50d364dd8ad715aa2fc409685d5029e2fec04f880f13da27bc4f989f10b5a20f440881711756266458c897512f6252c0d0817d11b21d6457a859115a1086e10d843e825b27c44f78acb17f22b2c4f889bf13da26cc4f689f315962b544dd89f1117e2fc446d8ad716d22b541aa882d069a25d4096898a869b2b445678353132225d40a9834d0c5d265e198888893230f4c444498b95aa000c5fa49658c061de238ccad70baa1c62444c5ad040e2222385c5f313ad09e613c870a92c7350c4eb4961813e19dc5658acf05c20864273495b965e215c59a485d959e35141ee8d4d048908961128a75137a2174287494d926e1f224a0cce30aa924ee4e5899e9247179c4e748498bfa180c4e742b5926e0ad2320c8490c810bd66b282f48f63359451845638ac634ea382c5631a7904ae2b1812a8487090c69d4603848634f22fec24302550f861f085fc8bf70f8430145f587c234e2112c2250bf514f61aa870484c314f42fa4197832e09820a6c14d15ad03de07880f6844f089c56845d78bae2b5231fc9590c7d0bbe29e82ee8f271c3c418881f103512de25b8ad68ee71dcc56a47838f062b5a35cc79315ad) (q (ReplayFast.packedGroup 6 0x14c2288acb009e055c0bf81950a1a26bc48181431031055e56a8057000638340298abb1bf2055c2ea8d6f18e224dc565870718be054c4b28a7f122a244461f85d10b9604744668d451d06013c56782e908a2266477a851f1d86065c700898b1c2a0fac72d8649100a09ac722831f0f2e0cc44ab85af045509ae1038ec309fa1b3c4038c391d8e1ff47318e4f14aa388460e88cf051a12ac58d843882af2b5422883f0823b266408e87890f160a5208ecad515a61124297899915aa10cc27c406f8f4a18fa033c58b0d95015e033811d00ae014c3ee806e823b2b4c08e844915a90476033805715aa0236569852f10421e34213899d09f1015e03380530fde015c037cad10f1a0a5c18f842313322b5414c848f10ae0d741168b99011a0ff457388ec80af1fbc5688423063e2b4c565806f05ca2b540c98acf00ae057429780670f1a0a6408e85a1145209ac154856a823b019c03787ef15a62b5429780530f1a0a64568831f08462b2c1728193159e015c08e84cb091e215c26183350ad60a84118406f96fe019e0298ad115aa11542368c25159e2b5c21182fb15a211442c58029133a2e944ba87c100de2e6445487ad0aca154c198866702ae019a17dcad715a2114418f82fb14d111b62ba845595962b5c0298ad508a22b4441a831f009e0bec198444f8e6a174a02bc03f00ae0df20a9c2250e6a054a1c2c9a7158a0e1221cced318762f02213c1930e2e20421e7ce77079d0f865008eea8777399c526434b8bce189a195c5fd0c4904ae095862486533c7c3ca431d92ea14a44bb428980360a220a1c20502850af63f18ad6832b00840ca40d581aa2b3a15ac32915a90a6622886b2814f029c565425b8b9e109a12ac613159d08ee1958ad28437086c56742398eb22b5210ec1cf07c1080e2278202839f15542fa419798e2338c1128c5f057906364cf818c8287050c2c682c3010a09cc12a4195803230aa0c7c9a7075d05d63b4872682c702144794153856a29d2033c83f00cd014e3f7805315a9031e567815d0439014e0298ad30a5e031c56b878d0d6611fc1ae8560818f2b3c02980c702c6014c569852f08ba1b2406382070b5a057414c87b702a606e411d848482c7081c56985ad02ba1edc14c8329066e08d422a40c79596031c56b878d11260c74096c677174d031e567805315a62b2c0ae85ad018e2b4409685d50c5d04b61bd81cf1596064c410805315a61d1c5d3820908d9031e029870f10422b2c56980c715a606540c78996818f0dec2ea871080a704b426b8ad716a604b4029816309ae2b5c29b800315a22b3c063867482c7014c096800315a2108c26b8ad7159e2e140a9831303261c5c4108567160a1ce45c04053959e2b2c096800315a220841aa853709ae2b5c5a48ba710a2175455a84cb013e096c233843900a504b6096810c8267233c252412d825a04cc26b8ad702ea065c5aa8ad110422b3c538804f170a058a0cbc4d715ae20842ea87471595058e56785ad0ab62222096c13309ae2b5c0ba85d506961a6456785ad025a2b3c54486dd1042065a096c1a9026604b436e87130de2157a099c25f0266135c56b81750baa229c4108acf14e22a2445586dd110625cc38b8a810cb608e41038619013e058c136884302be22ec16bc51505ad04ce45588a715a2135c56b83bb159e2e14410817514e2013c5aa82070bee055c09982350f6e09b4421891e8bef2b4421183310bed0eee26b8ad702ea17541a58999159610cc1dd8acf0d7a1efc568842316aa09642c589e1063e3094116856506620ff444b813904fa2b7a2adc3d1159e081c1988a7702ae08d42ad46fd869620dc1dd417582ea220c4cc873d09ae2b5c455824c8cff31c456585770da516664718b9711cd109e2cc842703ed19b6455887c8caf027c5d3462f9042193c45388a90f5a29c41dd81bf013e184a115cad70b1a08aa316cdf90df117ae62f847884572b5c1b3822b02c229222eec963126109fe1e283c904fd170647b88ea8aeb227c327456f8dd61c520cbc207032d09ee13d832e8a3b20244c88ae289bb163426e81e689fb383427dc61b08e913762c684c488c7146c2b7417582ea118c23fcad515ae1e342194475958e146c60a446382ea2b5c53d878d09ba2d3a19fc9b7143e266a0bac17503e9060e33686570ae905d63168ad508a205d40c141978cb606fc0b14183974a1a5a0bac19702ea1a640c186dd1042065c0ba8883159e2b2c1748751159e2a243c5865b037e195430c809f0d3a11fa0bacad515a60dec297845d0e3a064c56785ad08c605d423a85c48343120c1bf4197832e2b545688ac909ae220c5678ba90c6a2b2c06388470ea21d2c45d419795aa2b4c1bd81a115a22b3c41081950662117419f874d032d137e5498c0a873b33fc1ce42638d2216bc13141838c66060a063c04f018d11fe3fc847f04d9135e3c6828489ab272c42e447f82be11fa229ce47158d0c8e2658810857b302c2fa8d4c80df2b4418f82bd13c208b40378322880f272c549437b95aa117427d43298a5e23fa17cc8db0d2d0b5e5548b550ac10af6568831f0b16101a12ccad1063e162c2e040d5843203520fdc42512fd062656787e1113905965678019138103f612e825901fd03ce6fc899f0601029e41d878480f716f4363403182820592013c7ef006220ec5658047005a) (ReplayFast.packedGroup 6 0x23456a813100a20e9a0bbc34f159d04c63878ad300a6290c19d8635176a2d1c4d1883b15e22ee444189590f5a238c2d3889702ee04c219dc33b011a2b541c8c6c3159d0cee56b8ad50baa2b4c5678219011a2b2c5c2833b00a223a4423835505c202fc1c883d10f861164208439187222b521d3cad7170a23a410c85d510ea005c55b405180a2003a1a7cad515ae11441d9433b811a2b3c56a834f113e0f32083cce312d5023656b8ad50baa041c17787cd020e2b5456b85d5011a0bbe22e849e811b2b4c046810715aa0d5402983b715a21c3c5678ad70d322aec4cc82ef159620ec31a8a2702de10144838959153e27ac576804507010bbe1db89990dba20843878a8904320b84177880312ea1ee446588d9037e060c1f1890d013e18643028abf00fd0bbe4cc870f0bfe19f419e82630f5e1f643bb875b15222a8432487670675041e56b8ad50baa2b3c1dc808d0dba20845688a8915ae2b542ea8acf0432014c56983b70d32299c5dc888303521eb40df83e30b66027c30c8abf16d902365678ad715aa17541dc8ad115aa2b3c046805315ae0864265819508a217544ec8ad314860d543cd83ef0546148c299870f13320e9c1d4810712a225543d887e91595041e3488263013e2f542f4408d95a2147c0298ad515ae11445698a431da61c3c4cf8d45159e17547618e4512223a0c67b8abb133237e472d8107107620c441e8acb18e225ec3838921126e253462f89891306338c04682610be614ec26a82ee832b10ac2e68194880b1d9431e41d1821607421d9cad70baa157c2b0434f95ae17541e68c250ae622ac1e883d3128d074601f83b3132505b60d88336820f014c33e8acf0432266456888830bfe0cf42d789490f5e15e41a7809f15222a8417080d50f8e1ddc4b8875b0c6e1d9c3b18107067607440b68638869f2b2c31a877702be26645dc834f176a06a44b08510879b1b0c5698a4315ae08642ea8451063e0f34421888308950ce65688a7d0a4e1e3414c89870baa248447085f910420ce42ab86cd080a1b4432d875481bb143c22f40238572080406e802306691b0e56b845d0e311af6761839b0d55046608c80b885df2f8c177414d95ae2ca4449814c8d67201c355c8050d5513ee4498348823b338c16386030df2267c08e44cf918622d44bf44a5922a13ec37c83d5099e201460e88cf094a1aaa0a6c7910299133e2f38805146e133c355458b959e0b8437184e6889711442c5844b0c221b0a177ca2b182a0bba2fecc310bfa2bca09cc1db0d4604e2355c95d1876065a2eece0d0c3631f2194c1790bb9065e6368329032d19d65468665186a19d4579427f946e09fc58746759866320a01ace45161e398c01a43e19dd231fc1f0464991be23644be42ef8d9e0bba31fc95d18d904ae2b1812a8c5f1c1409545bd873a1c12147cc19078a0a3a0b5cce302d505560a2801f003616f40aa445f880e117a0bccc1f183a05e2147cc19051e146a301c6cf18b2147c30144ed85ca316473184ec8c4f01644cf40359c8a00d222cc09f0bd10d9622c8365066224d228dce0d17a6146a285cd45159e142c28d462592622824172444b88962e1a0b5c05905f503ae0b58652806b03ac002803481d7391456887fd01d600d670680348c430e6c76986ee8c2724345b085fe8a37306428d85ce8c0f0b9428d85848c07391c51b42ef900e14143308c3105de2bca2fecc2d18e5064677481908bcf396c2f342f5880e0bd20e7c86b1446226a0c6c1e102a6180c19581cf137229fc5f183d5182a0632177c95d18da30b2145cd2f05150b9e17786211c060b9a0aac01b003e05520abc1e102ae09aa1cec94d126e0e720c8ceef03210ca677683288bef3b2476c45f59c062f921ddcafb0775179e5f383ba87ab0f541dd41cf839e263a2f1c9cb131d173e5e38be88b0b2f1c72842e594aa3942145c58505c90a261458ad68047008c14445bf98aa24b22d9ca990b650d4e1a987a28b0b054c49d456b94fe248c61f456794da2a3c535456195aa13d40138a68894b1294403409787a6025a285c99f0a15157e0cc84f4889f0064227455b840210e20a9c15304d509be449826e8a6f33dc18044d795ae135c49745298e8a2902252c4a50d9d137e04f86190665135e5cd854a80831ff402084c2899f316440344c393f2178a0c7c677031d12c635582ac895724742df447f8892257a236cd2f159e35141ee85dc85170ddc145415580461da40aa421d9a5e338c10e8bb0826730740994463959e35141ee84330f1d11562598b4b096110ce67b8432889f2b3c1708201003e00841928b1d135510e64378438887f383453f891508ea2ec217ac245087e0bd221cc325121510ce671899f0e15109e18d86108757290c56e437b8332080a17dcec918790b9656784df133d0a567068463060100d63fe80350fe2181c337426b83c21f22115c7050ef1077e0ef81c483ef0ecc4d0419798662bca0cac58503ed0486241851280db048403641938df61ffc5a24157889e15520a1c4cf159904762e98b0a811b25943e2405795aa175456a819306f5014e02b805315aa023456b8a070f1a236c596843315a62e942978560811b014c4ce8ad500ae02344ba85d5114e22a43d686fc811b2b542288b9300ae014c0018af115aa11440298acf15a602341d5405380ae04745968acf15aa))) (q (q (ReplayFast.packedGroup 6 0xdf601c86fa846f16b422e80a9047a12143f0823717590d9619c81b3069e2b3c56a83650b5a083c2ea819b162a02a45df43658baa0cdc5e8433f95920cfa1a7c339069e2b2c3158ad31106268c521873f104a238c4ac839508350d3e5698a99110626ec56589a30c6a1c2434e844286732b2419c833f95aa175426582b9121e2b3a19ccad50baa2b3c1dc83388677290c5658635107619343d8433994ce2b4a0bccc15158e05e43c7432591b611743e68bb284472b4c56785ad03ca088a13cc09f159e16b412a41ad8d3a1f6c0d686eb04f10c26567800f041e0c942a38786812b02540a2848c85db2b3c2d6886e85772b5c3d0892e8543041c3c7429f801e34bc56789ad18de24dc121877907ba351415c82451096132c350894c853b2b1c5f5896f18f50a5e3bc856a850b19dc370417792b205da029c053159103761128cf7133e0372137c42311e5096653f8e0d122a10fc56387b5080d07ee0fd858e81c7043c20f80e2848f28f4516833e847f34bc49b8243129a1de467b8ce3133e143c17a4235811604242da423190ca01ea051c665141225140c14095812a028a10fc8a5043e14320c1c5f716260f840c1422b88a215020c8c95d0321088e3f0861e843331b43108b12841b0bb426441e38a4a3062083ccf7020d06fe25f8b2e832330bc3778191188d06566718cf70be5060e3058c1315e505b6013803282cf00e40138580821b04340078b7a829b2e9433c411b8f660c4c60b410397a603862928a3680572a3401540d9907614c4309849081ab1c3c41d846a80570fe43328c7f0bf9008e01c8388801f2b54007802b02ce2b2c028878d01b2008c54a883f159e2ca410c88cd06aa132c22881950f360fbc2918533033203542288acb170a0d94198857f0741035606a802b01b2008c3c68b29159e003c56a83390c1d03565ed833b162a027408183350f3a169406a40d9959e2b54015878d0046003c1428ad1063e0a6414b835510ae123c0fb842302ce22bc0d5828715ed003e029802314ce2b54015878d053226644418bb91532290c567800f14fa053455d88cd0fae24840d881830f9e0d7427a86a510422c5442a8315008a0e1c36c82230ca5003e029802314ce2b54015878d050a0a644cc8883153226945218ad108460c7c2cf800f091e121c42b81490506036427581e30e1e20841c680e10e4a06dc41585c3023605b42e388ec82db2b4421184030122157412c411b80a600ac56a8023110626643c68285063e0a6454c859f10ae290c2478a67001e036427581e3090e2b3c0df8acf0dc60b845218ad5053a0a8414f858b0f8e13d408d816d04dd06fe0298023148600ac3c6828505320c7c54c859f091e220c2758999090e052414188570846299c37182e117722694265870f10420e340708725036e20ac2e18765037e25b42b687bb061222ac23e41e38846010c29a80e0837f2a643c687d70806060c10c87c70b75038618f868906fa22ac1e040d9959e2b5424b849b094221f4106858a80d301a43e8408d93320d7429a87d080472b540118acf0056014c0b38acb12421e34569818703c6038405f844901b206fc722891119ee31c44a6822b133e317c23c84d5187e29f45148e0d1d06147c55d8df9122a08c439b82a91cb628ac04688070d9e10e4563423180562b4c01182bb0086059c56580bf06d61094034823e837f2b3c0158ad302ce2b2c1708893037d078e56a852d06aa23d2070c02b00462b440b38acb057601be04881e280472b3c0158ad302ce2b2c56a802300de0b842d6845d0baa02fc22782b106f6217c26e819b015200fc08580e1034501be1a78ad300462b3c56a802b1126059c56582e10b5a086422e85d5017e1c3c15c886f00de21d41d280a9066a1bfc123823080df06c404e866b010a1964341833302be154411a86d700de2b021d2c5d5017e0b84158819908ba21d419b8373815208f21a7cad300462b44567802b02ce2b2c56a8b85111202a443a402395a608e4015891100a633dc67182c7133e174c382816718e2143c2f1837318be135461f8e0d101a210c56587071daa2b4c7418abb112637e45678d45122a0b8413086f9037e3b0c1cd834f00562b4c1b9889300a6059c5658acf05c206fc1cd8ec31c1a2aec6fc899f1a8a33dc6718c5f0e0e31c413086f9058e174c382850f0bc6135448a8911187e02fc76a8e8308460ea460f8022869f156c1a741bf959e29f4410878d0dba2ce40df865b0402137a1b9cad304722b3c12f889f1bf222ac568870f05360dcc41086dd1016273439243738056014c0b38acb122233dc67182c7133e174c3828c710a1e178c62f84d5187e2b4c1cd8ec31c1a391c3838ed51d0635141308e5b094908fe0de823f0e75003e0078c250c6e0dca1d0c5230a660e941d087e88753396c60c86030bce1aca1b9c99910ce0dca1c8ca2d0ece1ca20bbc9a30c6a1cfc43b8176871b133c4608722811b0234569434f9c8a2b1c5688c21146e1aac28f850286770d5418a8131071a144a0bbc68b07561332098c0a91921023676a86bc80572b54046839115ae2b54228833b00a62b4c56a8ad70baa04c4046835502ee0d3c5678219108e0ea44ce870f15a620ec2988355035e003c0158637164a1abc20b86130cee1a740d6869f166d0ea61d4819911590ea656b813115aa17541f7434f959e) (ReplayFast.packedGroup 6 0x2b24387801300160e5c28b840e801701645698a99021a081c05489bb00162b2c0a68591009626a421782cb07fe25ec212829107ae0414633840e80972b2c0a68b85021a1644103804b00f20f9c1618293109e0d841af833108ce0c4203cc10d00b22b4c0548acb029a0f5c005820d1532081c4dd87b9018203943d0888b18ce12ec07e8078820b01e45e18271149622dc01f83190fc103f6086827100260164569814d01222b2c10380a9029208bc2b88a991126097c45387af05060ddc0be81308097002c02c8ad3021a05345658b850b22081c00c801b003a012c085878111d203f400c801d00361e04565810b0096004c02c8ad3029a0cc40d981830dc603fa07ec57d01fa2b0c1788c67020a103a0c1c83f101e103a0a6c05915a602a41a38ad0804b081c012811c826326ec450856710222b445ba81ed072208dc44c40d580ee13ba01ec0530b1a081c2288ac90586087c0a3803d102d02a605487ee816f0c5428940a980b22b4c009835d15920a44086858d040e114400580e70dc6266444987cf06ee322458386a5004e02da040c55519ee35bc2f9845e80cb338c67b8c5f06e1004e0408ad100b22b4c4cc8ac90026255c476401381022b440098acb021a083c02c8ad3057202fc443834715760b3c1ae81bd08a21634472841d00c902060098acb00b22b4c0058097159211440268011133202a2009cac908a20ae402c8ad30016132c487801315a22a64483800b174a1a9406a80810c25004e02c8ad3133a004c00880a88027002c15c820f021a2b0c2658013033204c2009c013033604c2009c591041e068c198801304ba15f2054c4230122164400b80a905c60d645318313110a10244ab84008263002c26582a3056104764d9887e80b30164005867a821b0434564411b92a2254c12540f3911a06a206ec0850cb2195c2ec40a39c8a383401a8a8d0145016622e800b1126097c45588a706ee1a941bd825f1126229c1bb813108ba002c1be88ab113e1a946fc8cf715920434697856307ba081c7418e0d0e0e0b846b7814d18e21de453f80dd1c1a097c44f8df91126229c1bb813105c235bc1be8ac9021a34bc67b856308ba002c0a68c710ef229fc48a856b0e0e22ac1ee82071d06147c5518c5f1daa24fc14586f901e6222403e83df1cb6338c443899f18fa3514176850b0da6242c2808059023a0b9427682b3079e0c2a079c25f113e37e47068893114e0ddc22e837d001604c4170814d18e2317c5648707021a35bc67b893f05161be45518ed50a3e34bc2b1877914fe24542b583dd040e3a0c2d68e4509fa192c079883f1a8a05941768353121624c451b8a090bda27e440387fd0a0a2a3433281830ce60e62079c25f1126229c1bb813105c2117400588ab0d4a203a06ecad11c8e222404883d30236396c67180dd18be034427e818d161e316440385051a8a0bb407984c3070e0bec1558ed50dc62054633883f00d6086c4cb437b9596145c1bd43878cde19cc3138c1d0d8104c6005845d1156227c64a837d0d4a2b240868291040e1634583813109ea20bc295802707ca0e7c1bd83e886fb117400583f086f70dec295800b08ba097c4558ac9001e0ae444f8c950522083c2c684f502622c540428995159e0f92170c20f005606c44ac8acf05c21fcc335437b80161f9a0efc58d001e077c45888e509c10dce22e84dc826311740058359015204c458384a9090905de565890102ed0d465658907133a19dc1a842a38546002c1e541a586e6081c56b82090f062b4c20a815d05d2095404f852f09ae2b2410289990506224c212804f122611843238885034a06e44a4868d0a8a1a0c29f891910690dce1008acb0cd10d9660f8c1d13550d3e62d83768693255c2d7434395ae0d24290434186ee2b5a19fc10b09110ce64fc84b48617141454682ab8cca060a131c4ab1295092e40087b08417006400f802100c9077e15c848109060c54105824b03450026004834306820c2c02181de84932b2c638870702a508f64ca82490b4208242a542379786141a0dac201159d05e65b9847c824706c44ac402b95922b54091800f0b2608dc7228ad1133e34bc67b856302560ae405f87070baa38347418e5b13322aec28f8df9159e35143bc892110ea0f7467181b508ce0d6416387c9109609146318915145608f441d8831107a25d463888a912f60b3c0838c5f10ca26244c181bd0f1e05e4386851d0d9e00d4403850504c62a8c01586bb1da5098e567820f1d062b4c76a82ed0b5a10e40c58373035508f62c98acf06b2119c15c820f017e175419c8467159e0b8456889990b261c3c10785d512aa16bc1318acf06b2119c15c820f017e175411e426395a6290c13188ed110615c43d785c505562a442d085970d8a1d6a19cc33915a2266438785d5148617fc33e85b30d7d0ce6569823d85da0ee40548283047a109419a8192846f08dc007820f05722b0c048859102462b542118039007e23a456788750fc20f441898baf0396102211bc091024602fc15c85888247048c454864f1595048e5678ad5069e0dec564833f15aa2b2c19c834f06ca0cdc1c3842502462c540da81a90259048e22e85d5192a0a4456785ad159618d415c820f134620ec2798b250a2214ac3bb809f02be099c13b8123046e10d41be81a2870f0d9456589a30c6a25f44ac883b1119)) (q (ReplayFast.packedGroup 6 0xd1e40385df03b90bf6731804081e703cc565424d9832180a123cc6b0776147c22941ef900e07767618ad31daa0e6c1eb41c59c8e396c1ea418999c617ca0bcc84b0f1e258a0b3c9070f610596103858d06da0c4c584815b8a9206aa096cce3058e1f244cf8cf70be6101c2314119831215a459e404b80962b2a034c2c300861464042813b029a1f5419b806881e3309419840bd959e03c40298e831cb6147c564823317c6177456783470766081c14889991c1a220c2c685b306da175c12e87af0dca3b4c042805d0b56255c05e818b078a0f241bc40f186da2b4a05ec93303760de413a8118814b014c6978ce3031901c641c82b90e8d017e2d787f9013e1a42002c10d039a2b240d880050b1a2b3c1038ad50522114455d805f157600145678ad512ae01c4228858d03622b244438013009e0fac16c8337062a05e2038cacb0259017e2d7825d06222dcc4ba85d10a9222ac23e8b8b062a0c6c1cf81a303562be402f8167112e2b2a009c0f11486004a002cacf1592043456a8291039a220c103858d08a202940868ad5036234bc078800510e215dc0e688831592147c4ab807112ae2b54228810d0b1a081c5648291036207345b989750baa17444bd832d1156234c5c5839f07e611ec241837f0072068c05e809f029e19dc40a8acb107e221c17e8553061902f656a85d51ade15dc086858d1592081c5b985d105220cb44ba88ab17160fcc0a38ce30aaa34bc6a2884b1212147c6fc823303c2090c3bc8a7f17c6396c5158e8308a203c40028871039a220c1d78943062215240dc84a70b7e38340c58ed313ea12f40098a6680e316cc1b68b111cb63b4c5658c711a8a1c1c4438937094e090c3bc8071112a234c55d8df904662b540868d2f084a16fc62f8e0d0056054c3218e831ade212c5158a7f07c102962d7825d06222dcc4ba85d1157615244558b8b07e6120c1168513035609f41b4843b077a2b843be8897013e2b2c16d847280e303c41268b070a2a004e0528cf7021a34bc2b185711ade2b2428f81c50ae200140098171152225d44bd898313121db42a188c9048e15ea009c10d0b1a2b245678ad50522081c37584570362045400287db0e1e18e40098543107e210c2d9863702ca2dcc4ba85d1157622ac0b38b8b08fa0e7c55740139592220c5678ad50dd6115c086858d00260a440d88115000a1f6c3d8870f0c72150c41f8637157601c405e81dd06260db42d6854916e625d42e88373115608b45c5831502b507762758611091a0c5409f87d4838b102c196820d1d8637e429c8163046617bc115870f087a1de44398a7f17c635bc67b810d1a5e158c3bc8a7f0aee3514135884b12122f84106851702c61b9c4868c5f08f203b44ba8c031d060a0c46c8c1910a638346108c7914120e92009c1cd066a004c21340a5814a210c3408acf15aa11442ea825c814b2b2437581b111062b3c56a8457021608042ea858d032e21d41c680a50c2105c6375888314222db40b88700828305042108ac8828326641f18ac905860214048808b15a22aec34d817f03ba07bc0e2833702820f0c1c043e380a61ac21ebc66107ad0f86484818a87af18fc1b8439598320a7437c8e47000638321b8c39506e230d2054c7d50151002e2ef800b1891004e0098ac88327064c56443cf80a611b21e6c53d15910f2e5588ad4812b0254564433f867e2b220b6c16d159108d611a8ac88783080433443b988ba002c38c43b7837a1ada1d9c2070016283a007c00f10d90ea6007888e874f083c0058a208687003c22040e181c22c3a081c103161d0a2600788b084c7220c340889306f60a241a188a704c50ab651c82ac874b201409843a1961e04c217acd2f05e906460c18190851733dc49f828a872b0e54579439787f60642007c00f15910e56619800b1859065e00581968217042c56b410982122b5a07ec0fd15ad0d3e1a78ad68323002c0c8438d80161aea1c2c00b0b0d062e005818a86fb002c1d3437b89f62b5a1bbc00b186d0dc60058c3086db002c1dc4367870a2b5a15ec00b057906260c48ad686c30f5c56b435f91da2b5a1abc00b17510d4e3f28ad6868f002c2a64319969a2b5a189c00b179d0c460058baa8617002c35c42f180162e1a157c2af15ad0b8e00585a2842b085456b42e1801629a2165c4e315ad0ace3428ad68563002c44842ab80162ada151c00b14a10a4e3238ad684bb002c1b642578e9e2b5a125c00b0b8908de5478ad6845729bc56b421f952e2b5a106c7a115ad07e64dd8ad683db29cc56b41e780160d9a0dec9c715ad066e3cf8ad682f711a40bd419784562b5a0c6c2c704861de20c1ca3707f505f60f089650ef209ac12180531a5d058e56b87a10805053635185e4826327e42378c8d15d219d46208ed318860e6c0cb410b95aa0426084800b1346193c14187c111520ddc201891711d904265ee844700162b240078acb159e22c41008b4f09960ae447e862916120b3c0de81ab06360a6423e4105800a04542b7400b80162b52073c3210b6102a60d1808302c501663d387f680971f5447840138212042c0f3400b959e016400580e7002602a402540fd907a07e203ccacb107625e2025cad3148626ec5dc834713322b942b883570c3a0a0c1bb8ad114e627744ea84250a72095c41c8ac916861a1428c870f102a011439887288017) (ReplayFast.packedGroup 6 0x396c00c8d450b921be42ee804d108616b437283c71da60024253818b183239141bb8b43170a0b9467180250a6d01366388ad5007a02f46b7800118be1a640028a81157637e400c83f5009a01fc03c404d8a3e0434697893704862b243838153052e1de453f8e5b0b92177470686f91a8a245410383dd1d06013467b87a3133e24c428d86cf100e177c03c886f1216282430383fb0b1a198c5d18371028e05ac636407f95762b54564829100020ac42e8828d00fe013c0ac80c705b20cdc05b407f95aa2b2414888831576001434c807f0362022405e8d6f021a34bc67b85630d3206c4135877914fe0a5c4cf821315920fd47418e0d0e0e396c28f8abb177237e40d48c5f122a2d1c23c8acf1a8a172463880ed07ba2e1437c85dd0a3600d45558e45070a201c76985df0b5a21bc331837118da069c17d8ce30da60e1a044cacb189d01fe5218a9b035206cc19b8b8b16e501e600482b0809b081c3db8ac90ff2057404e8009004900664cc82071592006401081c304ea026c44389570f5e16bc5488aa104d21fe4133883f02be18e4521898500fe180408a86c50c0a23241b5403d8002001456a810d08a21634103809515922dcc141898713321ee412f81b30e2622ac01e87d5062a215450a847c807b0cfc01e858d040e2b2414488870692047201ec81908f900160028ad4804b013c47480a4800b00040d88bdd16e60224567804d1ade38346fc8ac918be1c1c0028c711a8a030437c8e83021a163447280790ba20024189839b0a92242c01e80e50e1e00942788203066d01e656780890506262456481b1000201e415888431332220c12f801314861c3c3e1894b0dca1afc140860910d100962d6858d11ca081c1488b8b073e2e8c3db8147090612b4116837f0a2623e4012803904fa0ef40ce83bf06d2067c570879d03fe0b6c15f81fd03d10396103829105d20fac4308b1a807b043469781e104860cac0a9877907ba212c1228c631c1a245460c8c211d86201407289310f4617ec01e8ce281cb38345048607191a201c61d837118da0fec620404d95920ae42ea802b009a02fc2338359062a08d450b40c1821a34bc0a9884b07ba24243c78d6f12561e8a044cacf01ca03045ee8df91c1a04346978c5f03c2090c0008ac90e0e001463881530ef22b540848d6f14fe24540b18a0b052e0d0414189171ce23b0c40a8853045616844c1898916e606c474183dd1a8a172437c84fd18422014080804f07d60b640ed833710aa0c5432e80450a260b2c67181490bb60f3c58781311412388c48280fd01110406741810d1a5e078412182971c1a1be43bc8a7f122a13f461088050f4603f4418893110e628241d04079809e0fac0ed8100800b0a0c07280c100022b5403c864f11562f745648b730002001203cc16302120d0449288150d5a0d4a002cacf040e2b54148845100f217440048b8b0b5a1edc0af84ad02ba2e3c0024079831e0ac2002ca4317a9000603c82831312000456589a3112e220c2a780050cee254419e83510c5604bc41982ad0b3103ae565870f174e053c28b40019596193c45480790002229c1b340799596193c4538b1f15020a0c565854f1106268c521883b0c6a01e437880f70ebe04140758a910d8902f656785d5159224ac228836d0e1e2b4c521825d108626644d288830f86252c37281710d29029656483eb021a081c4cc88b91bf224ac6b78d2f0bae065c0d383d319c602947228a7f0aaa172405e41678a5e05060bf81668227221444184e480db05742d68207174e01e430f827904460a340ea81c9007e01b2068c8a9159626645d3883b0c6a1c3c338881501e62a2c2388bd50eba10dc52388d1118e1f2c25881ce80bf33dc068400b99c615546b7810d1a5e1722004cac90012172c2e887ef021a1a4a004c5d5157637e47068d6f021a05f453f89151a5e0f746a2834b18c62b244cc851f15a6081c2e585d11d06002472285910846396c1d98ce30aaa17240058e0d157637e40868d2f040e16441d98ce30aaa172437c817d14fe24546a28113021a2aec6fc8e0d02fa29fc48a8999040e34bc2aa85c9072a3884146805f12360a0a089c433051d002e05a86cf100e043472d8591159202446fc8e0d0baa35bc62f817d14fe245428f8d45040e2d5469786151612309467185550b92002c1f5833103ce0d24033400b9c1a1be46718ed315a604341ee85d51ade172c2e88d2f19ee10cc521899f0e1e0a3c498800b0b0a282433f86130e81002613f8ac90086044c0a085cb0ba204340bf82c30b1a051c004825084ff338c0868d2f07ba35141a585d518be05f46b78a7f18c615542e484fd157637e470689150df23084564851f1da63a0c13f864f1cb61b3c40383791c46231c3278d6f021a05f453f8d2f0aaa172427e8e0d1da62b4c74186cf100e0de471188c91076241c0828a8484ff17546b7810d02fa29fc69785550b9213f46a28ed315a6172c2e88acb18e21c1c2fd8e5b04fe1b3c1d743b39592108c0868444875f201c0054167933213e2089c5d5157637e47068d6f021a317c0be8a7f122a34bc1ee8d450696318c0f08ac90a3e3b4c5698e8319ee1f2452185c90df213f46108e5b0d9e201c0058379153a044c0b38478874b18d441d863a872f201c51b8661072d0de637c8a371cc61ff42ef8a8d0316199463f8c7306e1)))) (q (q (ReplayFast.packedGroup 6 0xa5c28f8a2b157637e41cd8e0d0ef229fc74181650032002c60e814e802f2b54228858d00f20d6418a80490496005c2498b06802f2b2415c8ad500f20d6418a8451021a012434380991576034c6428df91c1a147c00b8011055639142c6824b1086396c0b0822f012a0b0c67182c71a5e090c1958d6f15fe3b0c7418ad31da6028c0c687af0f86317c63885db14fe318c4aa8957013e155410e8259145602e437c86f7100a242c0dd839681332b2456a84510b1a01e43438049062a122c12582f706b20afc1648abb0a261784583404995922b542288079062a122c2c6868706b20afc16485d100920c445d782f70932026438f871a8133002456740499592043403c86870a3e0f447228e5b05722b542e8858d08a20c5424580951a5e0b0c67182c7048635bc15f82c910723b0c7418099068a130426c80491da61b7c62f8779124629fc55d8df917c628ac402866106e231b44ae88070dee305410e8b4918e102665648ad500f20d6418a868708a2122c04c82dd0e3502662e882bf0fa601e45648ad508a20c54245868706b21c6c55d837f01662b2456a810d0b1a114404a803f02b501e65648ad508a2163457f82bf0592040c56482b910722d24564810d01323b4c56a84510b1a0254565811f066a01e2081cad1106a108c4af831f165e0f4c09f83fd03460cdc17f802700720e2416682dd15c2174464440a395a62b54228858d0496241c4218acf0f5e02944a88a430f6101e662f8ac915961c1c08682c3057235bc638821d19c6176c7698ad5024a040c02783cf15920ae455d8df91d863a0c72d851f1ade043469782c319c60b1c121877914fe248c32085dd100a383430d8ad508a22bfc28d86f7100e028c03c80350201040e56482b91da6049455d8df91d863a0c72d851f18be2b2c383810d058635bc638821d1a5e338c16382430ef229fc49186410bba2014706861b15aa114457f805f0a361bdc40380a302063914612807882072b2415c810d058635bc10e8e830206054a051ce83183a0b4c051412595920ae46b7810d1a5e0b0c67182c70486317c3bc8a7f12462b2c3838c71043a190456a84511d863a0c00183550a4a05b402f85f5017a20140928e4508ea1bdc4038abb1bf231e40a9412595920c7c0fb8078823f2b2415c8d6f021a34bc1618ce3058e090c62f877914fe248c565870718e208743208ad5023e0d5455d8bda823f2b54228831b091602cc564871b1c1a186c56a8021003a1b6c60f845115923b0c741835b00f2391405e84fd1576201437b8df90cc204ba04cc09915920ae441c8b4881332b240868ad508a2163404a80df013213043b586df165e391456886c715960cd40b1836f1c41037e2e885a9061502660b8809900472b242108ad508a22bfc2c68ad1106a257c18f83d3027e0ff42268337059a008a04ccac902e2043415f82c910522b54228858d012a0264092831b023e0c7c722810d1a5e2b241618ce3058e090c15c8ad50a5e1f243bc8d6f0a5a0a5c7068cf708a2163404a8ec31d060dd42f98df901be096437c8083146e20140ac4099959205c4210810d15aa11442c6809515fe026472284c712be047c09f896705a60cc41b9840d0d95049656482b915aa1c3c41c858d04821b1c249822f092a1ccc409409995920b2415f882902e2049408b8099024a2b242108ad5021a11442c6847707e61bec01f859b159d02665648ad508b60afc164882902e2049408b842115fe1bec4b3803f03460dcc3f88ac9057235bc0868d2f0586338c16382430aaa1de453f8e5b12462b542c68241045e3b0c7418abb1bf22f8c5158805021a34bc7418acf0b9216b404c8c1504ce1bdc25081ee829f3b540c54125959204940868ad508a2163404a86c70ed6047c0a7816282e32b2415f82c910522b545dd84bf15aa1b1c228876b165e2b44722810d15922b54228858d012a053c56583350dbe058e56482b91ade043469782c319c60b1c1218c710ef229fc4918ad51d863a0c62f8375043a37e43208c15010620140b1800300be05ae63c815882c73b0c7418ac9057235bc0868d2f0586338c163824318e21de453f8923043a19046fc8c150106201470686f9146e0566646880702a70fec080414f95920ae456a8451107220ec4d188130e3a13e20a1c9f713ea250a098ca2b14fe062a097c6f9100e064208ec11d000a0dea08ec68113320aec13141159c8a04346978e0d1cb63b0c28f8cf71486158c3d88c71129a35143bc85c910961be421f8a370d9e398c57483030202042674183fa820b1a044cc87af04c6260448b816282033b0c6208c4304320dc207ec45515a502064cf8080818f081c10540c1982a30a205ece5b048d02de5068a8312a62a440a189b081130b0c4f189e501261bb2041c51f185101fe722818280f30c7c21180910b22116c198808312b6019a026c9270a95006601e8207000a00043dc804d168e0ba400c85ad00fe2c6a00cc10d1a5e0f7400286990f7235141a5817d15aa02f46b78a7f18c6000455d804d168e0ba45b98ba51bf2147c54083f5040e2b247418e0d1da6002401280bb013a2e1472d890700320cfc3478e45094e06ac515818b1712002a026cabb1bf2383456a803d017a35bc0868d2f18e224dc121800115921c1c62f81530ef229fc48a82971106266428f80050d322a041fa83dd1d06) (q (ReplayFast.packedGroup 6 0x39141cc40a395a63b5437b88070a0a00a4567820715aa11743f78df900163a0c1fd8c791c8a028a057c7ef1bf2002c601810d1a5e33dc2b1877914fe2f842e7823317c6024c7418e4718f23164403850515a2338c62f8ad503ea396c057800b0fde37e463c8e63133e3a0c0208acf021a1c1c3f78df91a5e0f741808d44815f2b3c04cc09901531174051c2f1000a222204cced30051025e1808584800b1fbc56a8291084630940028330812b147c3f78df90016300c4cf8707021a34bc7418ed3159e35141ee8aab0602201c2828607021200a201ec10d1a5e33dc567899f00f203b408687ef168639140058df91a5e33dc2b1877914fe30541198be315a2147c6148e8318f231644038505007a3a0c1fd802900323b52049cc210389019e6978acf1a8a0f740bc400b80ce35bc005810d1a5e2b2462f82490b9101e62f58ac880cf2b3c56a85d5001631c4565810d1592248403c406395aa0bba005cad5021a018c564800b0baa019c0498c6f00f1024e564800b00c6019c56a8593021a0226697812c8023025c008407999c608946978acf1a8a0f74160884b0541019e15c80430ede2b542ea820f056e010c4ce80f5159e2b542ea820f056e0b540c380430522061422e818105c60e4a02ecad5040e2d4c34b89fd004a074c06e85590295002e5678ac900c635bc0868d2f0016019c56a8207133a2d4c0bf805d15aa11740b3405d95a6002457888830dd22e4c27b81d703a6076432f88e901ba01742ac84e680cf09ac2e44063959e043469782f30b92267456a8067159220ec0868d2f05e6172431a899d15aa290c44186e9040e2b54000826b1282018c0bf817b11c60ad400484f505f227f423381d70faa1abc54385b880cf2b4c22e8067040e03e458c826a80cf31bc112894d19c605fc29784f880c709ac5a9894080af2b543f78355021a16441b1404b8e1e073425c8305066a011459d404980c60d5408682910002163422888e507960cbc1f28121174500f656a8355021a163422881a707ee00f4296881d062500f656a8acb021a000410386150092163437a87bf086225444aa894f007a27a44ef8a830e1e022416184a306aa2b4c2b887db035a07043798bdb018a188c397404980c60d5408682c4807b0d5401e82c300860a4403180010f7e022c0498a1306420ec428983830f3a0cbc13d8a4e807b043410380010b0609dc1fb8a450f7e024c5098b9c806f180c09986ce802321d4008837c805b161417e4029951a199464183708047008c3a987de8047236446f8974802b0044351814d0ee600dc3b486370ef50036706818a800b1744086858d042204fc1f98b8b18ca13c442c800880030004568801515aa00140018026800b00540008ad1001a15c43878a4313320e9400287670ec62a444b4400d804e2b240008ad100462aec6fc82331ade04346978cf70ac6267c56a851f1cb639147618e83159631c4383800d0ef229fc3d48c1514561bdc402880702020fec63c85eb01d9009e00c8ace8047005456a845100022b44086858d1592083c2ea83a7012a16cc3d7895115760cec5b98acf061216fc01e401580022b4400a8ad315aa000c297845d133222e46fc80570282043469781e1048635bc568851f1cb639147618e830ef20a5c53f8a2b100a077440386cf182a002a00acec31d060004568851f1cb6391456a80150baa04346978cf70ac607843e48d6f12461de453f87a9145620140ee88070d9e17243f6401595a60e32006c00115a2000c0868d6f18be0a2a002c70f01b1000656a845115920434048800512be108c18f848b027e00041aa81f7001a2b2456a8c2502da2d6a006c33100ce0a1c3798ace80032b54228895f027e0c7c245858d00522b242118091000a0004008835b007230941c485750166012a000cad5004600342e8810d08a2257c09f831f091616340148ac908460a4404880050662019c1438027002a084c0548059000200fc08b80d6804f2b242118ad508a2257c09f833100460c7c2c6802903460cdc56a8451000a04342c68ac915760c340638ace801b2b54228895f027e00b456a800d004e0eb2016c2e1159d008e5648835021a2b240488005005a159458b87ef004500b61e983d115aa114401682111492009c4da402d959204340488005162e265456a84510b1a20d42118b2f063e0f4c19883fd066e00e443c802f0711008e56a8ac901e220d2002c00503e9005e6978c190652173a002cac905722b540028355002e0334067810d08a2163404a82c3107200b4024802d000a2b2400b8553106a008c5ee40498622152419785bf07120c7c18d8ad103562d244c38acb12ee1c3c0e888b5116605d2016cac915aa00141aa8017019a033c22882bf05921634125802d15aa1144002858d0496005c4408022805b2b44343895f063e2cbc09f838905ee0af42f0802d09fd008e5648ad506aa033406782bf05920e0435a8ace800b2b2400b80cd019e2b540118ad3009200040028ad506b20c54440837e800b1f540d98ad3000a1ee2000c00115a501262288ac915a21a1c41a895f063e0f4c09f888303460cdc3ea802d12720e2456582d7113e1702011cac915aa114415f82c901be01245688687004606fa024cac9002e2aec4cc80cd019e396c4ba88ab0d1202bc7228acf159204341618ce31a5e0ae46b782c70486) (ReplayFast.packedGroup 6 0x18a056caf705320a1c245407d95922b542118ad100c7000c00040219592079405688db0146002c2d0806307fa0a1c0e584b2803b008400e831b00f500ce18a832115922b54019891300fa034404e832d11261ebc04a8957059e06c40138887034618a409b85be81bf2b2404582530dea082431440dd9592244c5e280850272068a019cac9008e00ca06ccac90572132c100820b16c5035e18f88c481ab224c04a408f95a2023c45e400180020472069c00102090136000804c81a3000434040cf8002042a066c0010429032600081bc818f000408c40c580020d3a05dc001096d02e600083b4816f000411e40b58002316c56b40b38002135a023c001008d02be0008360815300041af40a780020c62052c0010f05028e00082a4813b00041db409980022ce204bc00104522b5a04ac001055d01fe000842c80fb0004596406d8002102a031c00105650176000892e80af0004149405180020d02024c00104ad00f60008236805b0004426402b8002087a013c0010419009600081f8803300040f6400b80021512004c00103350016504802c80030014000800900562b4c706867b0012000456a85d5004900267068018800b00040028ad500162b241488009001600660008ad5000500265d38acf013e081c004845d0a5e2c34175806d003100260008acf15aa002422880a480170014565883b15921fbc01e80271c8a108c04880490b222b54567800b18ca0ea2005c00518de04346978d45007a009c7228049159e081c02b810707ba000428f8e5b126e090c19587ef1bf21de44dc8be300162f8405a8e830df2149412688070a0a2b546b78931141200b404c4049800a000456a804915a62b3c1dc8024807b0434697800518de24dc121877915aa29fc11f8d6f030e2b242ea829e804f0434697800518de24dc121832b0fde37e43bc89b90002147c0058be3018200f40fa80490e1e2b240138ace80932b2c1428176807b3a0c000800b0fde37e460a86f7100e147c72d810d15a63b545648379183e30740b28ace80032b440028acb133a2b54000803d03ea20ec2b880490fde07d45688ac908462b540868acf00a21c3c0028acb00ee2b22028cc65158501265788a67177218d45218883014e2bbc4538529184e03cc56788e301ee1a7434f86f10e021dfc38a8a9106ae23ec4bd84e90e0500f65648ad115aa2b4c5678207015100ae0028acb10761fbc00080c8804f04342c68b09000a2b2c4ce8ad50fde25ec21280d50b7d00960028acb133a00044ba897b0f82260c4c480d0800b2d3c01e8e4515aa001456485930056000c4cc8e0d0a3e35bc3f78df90466396c0058001021a34bc7418acf040e0ba4012845d08ca0bb458c815d0b5a338c04f809b06ca044c16389490c86090c4aa8a2b0ef2049c53f818b004e3b52012c005159e0ba40868207169e00f47228ad51592164c01580031c1a147c6b787ef1bf208cc72d800b000234bc7418ad31da600241fa8025014a02ec04e832500ba1a3c3a08ce30c860634098403d9332185c56a8ac900561fbc00281f50846000c01e80510ba2018c564804880c72b3c072800880a3164456a8005009e0a8c024cb85159d00f656a8ac9000a07d4048804f066200f456a80050fde2b24015807d0b2620e414d870f000201145828739102500f60868b1680572b2456a8005009e2b443438acf170a0b62002c0051591008e5688e45182a1bda008c07f15a1003672d8036800b1fbc0068ad108461a1c56a83db001a2b4400880050e1e06cc31a8423012220ec4ce825f00ee256433b81108023003400281f51cb62b4400886350fde108c08685910d0e391c41d8df9046634bc67b856300162b540008e8301f603e43ea870f0ef229fc5f18c1507aa2b3c10d813715a63b4c1fa83ab14861d045d089710316057c7068c6504d90036011800d0719008e00587ef1bf2008c70686f9000a1c3c0158ed5001a147c41d8ad5021a0a446978cf70ac617542e881c7174a01dc1678d6f0ef20a5c5678d4505da29fc1ee8be11cb631a401e800b0fde37e437c8001021a34bc741801d0042307c5c488ef183210cc3128376807b0cd40c980fb01f22e2c19940238e1e2b54002883b133a00f4333897500461f7c46a84710cfa05bc58f833d0f7900f6031800c805700140158677189d00ae002800d133a241c0a1882312a21ec2006c005133a2b4c0068b4912f6260c41d870f0a6215c44ce8001120e046c34886a90c7602dc362400d95a6001441d8001001a2b542ea87ef00020d540288acf135a06640ef400d80562bc44808122800b001401e8ce3000a2b546b785d5001a0e3201ecd6f15aa2484567400d800a0044722800b0fde37e40868d2f19ee158c638894d0ef235bc4cf850f05ea30541198be315a2147c6148ad50baa083c0008e8315a63b4c1fa8acf0b1a2c24144890b1cb6012400640119ade2b540088ace800b31c467b810d007a338c4cf838b015e1fbc6fc800b007a267c0868cf719c60e2c6018d2f0ac61de453f8be10b9e08cc5f180931d06028c67b8c7118be00f4671899f021a0e2c3f78df90016300c69785630ef229fc5f085cf04662f8c04980950a3e1c1c7418acf07ba2aac40385051a8a025c08683dd133e31c438387ef1bf234bc6a2830100020fd428f8e8306da0c4c084866306e231b417d8673000a))) (q (q (ReplayFast.packedGroup 6 0xa0c4c3835d171614ac43e40059592004476a800119ee0434697812b0ac6338c163899f0ba61de40018acf07ba35144258245060e2b5404080210c8217d472d80050037000c19640059bf2108c1ae8c0313c2001c04980370a0a00a40028ac9000616740488ad515a6112456780b5071e224c028830f0a7211ec25740059c1a3a0c1418893000a260c4c480c51c4602cc3c989050091004676a800119ee0434697812b0ac6338c163899f0ba61de40018acf07ba35144258245060e3914008802900363b54008802915a6000467b810d1a5e04ac2b18ce3058e267c2e9877900062b3c1ee8d4510960914183812d0a3e396c72286411456141437b823909f9006e04080210c8217d423a80830dee1412008c003065a2b246fc801b1c1a000c567810d000233dc04486f9005600841448e831126004406284a70caa0262015c01b1cb637e40868acf07ba351467182c7000233dc4cf85d31a5e06540bc8e83006900864cf8d2f1ade0624076401b9c8a2b4c0018001133e338c0868d2f19ee08e46b78189010203b4084801998f20cb46fc400b9c1a2aec316400783c6146a001cacf000e000c05780a50176009c4f380d48007002c001400d804e1ee2005cac9001a000467b802118e20e7431785bd133e00bc671850f0bc6001c086823f060e0f74565870700ca19046a28d2f1cb62b440488e470166002c1008d6f00be14e462f85f500820b9c23a8a2b0d9e0384731803880172b24003801b029202cc015803d15a600340008cf7004231c41ce862f0b7a267c0178ce30a1e178c086823f060e0f74565870700ca19046a28d2f1cb62b442ce80911c8e002c4d98c5f12161c342fa8475017a00645648007021a2b442ce80911072093c1388bc315aa1124017870f00422b2c12d8047008a0e445ba81eb063a2eec3364047959202fc5b985b6803335bc17380e10c06398c020803880172b24003801b016600f456a8ad3089200bc387802115962b442ce8091064614e415c825b0686003c138800b1592052438780910032278c322872b008a134429a81fb11560a6a005c00b139a191402280e317760d7443e40419592209c40f802b1cde39c45d08087082628b4211804a80733b54574850500523a0c3fe401b95920434568859d012212bc29c82b9036a134a006cac9021a1c3c5688742800f2b243878ad10b3a0244003814504e60034068810d0f5602dc3b8400d95a216740038ad515a6112426240079592000467b802118e20e7431785bd133e00bc671850f0bc613541838d4507ba2b2c3838ad10b3a02447238ad518be0984320810d0e1a17d423a81c500360034564809d01a20004387802115962b442ce80911332108c44980970f5e18e41138007066a02542f88027101d006e211801b15921c1c3868d2f04c22c3c070812905ce03646b7400d9592008456587070002267c0178ce318be31c467b870d1a5e098476183dd1cb62b442ce80911c8e00340688e83100a00e456480d115a2167456a899908461ebc29a85bf063e023a01ccb0f08461ebc62c8e63044e201c19a85f11ade0a540208100801b2b240108c71000233dc5658707005e338c4cf8c5f04c2391c01c8ac915a60f740178ce30002267c0108acb0e0e31c4568859d19ee2b5402382f31d060b9c0064047959220fc5688b3f079900e6587801b98b2006a006c00d068d00be5648ad105860084565806e80432b243878077021a20ec568859d01222b543ee8651133a22ac3e7831f045a278457b827d00b2082440a8299054e0aa427a401f8412080440a401b9d060d1a000cacf0002000e01380090f710006564800110720ae429c400195922b540008003059e007c00d803f06ba0cb426d401f9592000402982df15aa0fac05184490a5e00844cc80c709f20f0410281a5008e2b2c0d183150461000e564800100a60b7c0518ad5003e05740108ad10122108c18f859d15ee01d40308327034a24f2000cac900a60b7c56a80a3003e000c0ae852f00422dcc0178039007e032c5cf8913062a013c56a844902ba0f0456580010162026c12a404f95a220d42ce81b91332069449e808f015203f2017c2df15aa0fac0518449003e0574297899906ba13e402380730a6a235a00fcac915aa028c2978021108628a42d0805d1332105446d84c5003e2b240298d2f014628a42d0841501161bd467182c704860a246b787f100c6000c72d8e0d0aaa1de414b85c914fe177430d8e83068e0a0c36788530539007e0d5803f06ba1f3c27c8b8f18ce14d41c088550c1a00ba001c0a302ba2b540018ad100aa007c02b804f014a01f2027cac905be08ec0a88201122620540278b9080af2b5420a8a290b420f3202acac905be2b540018ad108460244051852f0042266402a82df15aa000c051802100ae2b2456a800315a2108c048807080af1f840d580aa80ab2b2c416804f066a11843878c67015a2b2456580550136221c4ba80ff083223541d18057129502b60d5803f0a3102ae1e08ac915a2108c19980ab01ae2bda051cad3014a028a038cac910761c3c038884100c1028e569806395aa018c03ecac90c522b54568831f08460a6442b8af709160d7403e822d0fdd01f60688ae70f5d00865648ad500fa2b54297815d003a0294564841503ca008446d842301462b4203ecad300fa029418d80ad15aa) (ReplayFast.packedGroup 5 0x30742538b3d00f625545cf85a101cd004e56480030a3e006c6fc823300020434638823f17c6001c722899f15961c1c0328c150106002c0028ec30023316418181dd0f31003e5648003003637e41198001021a31c411f8be3000e39144cf8acb0e0e0f740328c150106002c0028ec319c634bc67b82b91ade35140108c7918b20c0c0ee833918be0c02003cac90e1e04342ce8e83002e003c564810d0e1e004c048800b15a6001456a8707000e0ae42658289003a09ba007cacb00ee2e940088b3d0fba0b445644007821a0004741800f07ba002c002899f19c634bc0018cf71ade02040108c5f000e31c405c8b1e800f158c3bc8a7f0bea35144918641000d005e564810d07ba002c0028d2f000233dc2b18ce3133e1de43878003041208046b780810042145c4918a7f0c8235142fa8acb18e2317c383800785ce001c04986f7068d004e3a18ac88023002c5698005003a2b52007c011004e2b2c41d870f003e145c005800e80232b24387802718ce06c42ce809115aa002c5698449000a000c5f98429050614640268929007e210c29f801d08fe0c7c03587e1013e1b5409f848b034609944438337093a0f7c18b400b8006033c000800b15920434697800119ee158c67187790006033c6b78a7f010200842fa89230c822b3c0028ad51cb6025c28f80d1013a0cb4069889313321ebc6fc88ab114e2564028895712a20b3c60180130c520a64443847d173231a454280330229002e56580eb067602e444980a712b200b442d4005800601b4001832d000a04340018acf07ba34bc0008cf70ac6338c163899f0ba61de46a2884b048a37e400583c1040201e46b7808100422f8460180170021002e56a835d1bf20014569810d00062b3c1ee8d2f000233dc2b18ce3058e267c2e987791a8a212c122800b04721494040802117c2300c60c80118dee0f62005c10d1bf200046978e0d001604b437c400b800204340018acf0016004416780231bf20f746978cf70ac6338c163899f0ba61de46a2884b048a383448a8c190dee00141ec402395922c243878c1d12161d043f089b30ec20fcc0db81a0802300142ce8df9021a2b3c1ee8d2f000233dc2b18ce3058e267c2e987791a8a212c1228e83100e04b4011400b800a37e40868acf07ba34bc0008cf70ac6338c163899f0ba61de46a2884b048a2b540948e0d122a000c60f800b1bf2043456783dd1a5e000467b856319c60b1c4cf85d30ef23514425824515aa04a4706891500063a0c00788070102008428d86f6801739145638e83100e3164096800b146d00160088005036a003e564859d0122003c56a825b15a6112456780030846)) (q (ReplayFast.packedGroup 4 0x193c3e08b73115201440b9881b0c621c843bd400995922b54002810d0012001c021800115a611241618b7302e61a8c0a68031014207cc0f88acf0276037419b87d500761dcc00a80db01d203bc2958749021e09b42ca8843041202cc1f6400995920014021800115a62b545b9817300d22b3a003cac9000a010c1618085026a06c458f8b73018602e2000cac9021a34bc0008cf70ac6000c00281570ef2051c741812b159e0f741a68e451a8a212c1228307000e033434c87c11bf23b0c03c8be300ce305404188051bf23914741899f019e35bc076816a800f001c03f8ac9000a0004521800315aa0b0c10480270012014458f89590d4e2f740d782210c662b2c5b980450a3205cc042814d027a1da44314007819200345648ad5000600145ee8b73008605cc01288db021a2b3c06f86290dea085c042814d02d20232002cacf1592002c0028ec3021a34bc0008cf70ac6338c3bc8003000e391400d8df90466147c0088ac90036003c4ce87cf15aa2e94000870f00ee20ec0058ad3000a007422484cb051221f428a86350eae05540d5803f09b500466b78081004229fc3208c1518f20304008400f95920434000899f15961c1c638806515aa002c5698005003600746fc80071c8a000c67b800f002600640108201051208e470686f9146e) (ReplayFast.packedGroup 1 0xe2848ad48003000c55d8ac915aa00045698449000a1c3c021800700122b2c41d8635174a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 45, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x400040008848000084090001400000000001020044020000020000000000000, 0x4000400088480000840a0001400000000001020044020000020000000000000, 0x40000000000000000000000000000002020000020000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400040008848000084090001400000000001020044020000020000000000000, 0x4000400088480000840a0001400000000001020044020000020000000000000, 0x40000000000000000000000000000002020000020000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 45
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000084090001400000000001020044020000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400040008848000084090001400000000001020044020000020000000000000 (by simp)
  refine peel_all [53, 77, 86, 90, 101, 108, 154, 156, 172, 175, 182, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000084090001400000000001020044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088480000840a0001400000000001020044020000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000400088480000840a0001400000000001020044020000020000000000000 (by simp)
  refine peel_all [53, 77, 86, 90, 101, 108, 154, 156, 173, 175, 182, 187, 207, 210, 215, 219, 234, 250] 0x4000400088480000840a0001400000000001020044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000000000000000000000000000002020000020000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40000000000000000000000000000002020000020000000000000000000 (by simp)
  refine peel_all [77, 101, 109, 234] 0x40000000000000000000000000000002020000020000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
