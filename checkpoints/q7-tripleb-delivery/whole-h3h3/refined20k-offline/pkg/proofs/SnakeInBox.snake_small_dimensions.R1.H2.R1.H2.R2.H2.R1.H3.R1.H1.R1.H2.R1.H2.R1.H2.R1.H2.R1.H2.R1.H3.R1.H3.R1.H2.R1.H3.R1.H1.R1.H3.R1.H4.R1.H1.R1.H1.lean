import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc54831)) (.fork (leaf 0xea1742c855) (leaf 0x122894))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18628c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde1ac3184b) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722d459895)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021f42e83d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1be2844f897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x116a2b)) (.fork (leaf 0xf61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8569236)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3945a8a5)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1181cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1642a815) (leaf 0x123896))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc78881)) (.fork (leaf 0x12223c46889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1ce2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f899) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d232463889)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x2022043e841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x15629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c23827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc33857) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x121812)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e22c457831)) (.fork (leaf 0xb215422815) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x10d18f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12222408809)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xba56d236)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2344580d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec578ab)) (leaf 0x1822844e821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x104a07) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c460881)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1d22a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1962ac45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c4e89b)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1c61cc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f18d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x118629450))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1be36c6b8d3)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea15429845) (leaf 0xce595242)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa1742c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb155b2b4)) (leaf 0x1ca2b4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1a432863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d459835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c69853)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc5089f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb956b236)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2344580d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x1c22844e891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x10218428821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc60881)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde19c2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15623c45883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c4e89b)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17e2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x20220430841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238440861)) (.fork (leaf 0x1be27c4781f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639471863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba36c668cb)) (leaf 0x15629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xcd593242)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b448831)) (.fork (leaf 0xea1642a815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842f821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11318f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1ce2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f89d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1722644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2d459835)) (.fork (leaf 0xee1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x6d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742681d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x340380600a113c26048020)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1a62cc49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1101df)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11b806)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be36c4f89b)) (leaf 0x1822844e899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x103163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239c728e3)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcf597242)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822c457831)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a859) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2744d895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f4768dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (leaf 0x1ca29451825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x10d197) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1161ef)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2844f88f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c578a7)) (leaf 0x1822844e891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a23346584d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842c821) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x15229c52889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c4f897)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1de2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xee15c29847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2022043c841) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b23542c855)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c6b8c7)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x121892)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x11018f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844f89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be27c4d897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbbd702de)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2744888d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x1c22844e821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c31827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa15422815) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021f43d875) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238460881)) (.fork (leaf 0x1a625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436851) (leaf 0x139842))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb6d66234)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2ec4f89b)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae15c23817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x11718d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc48831)) (.fork (leaf 0xea1642a845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19224444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xea19431845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x18620c21803)) (.fork (leaf 0x114197) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1da2f45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x16a2cc52895)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2844f81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec568ab)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x340580a012223846010) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235464859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2ec4e89b)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x10f195) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10e18d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ba36c6a8d3)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcdd94242)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0x123816))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1161bf)) (.fork (leaf 0x1021842e859) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7e881)) (.fork (leaf 0x11518f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e1dd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1ce2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2d44e895)) (.fork (leaf 0x14227c4e821) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x19222424809)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1be2fc4f897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x72064)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x15e2ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0x128820))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x1141a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1021f43d83d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141df)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c698cb)) (.fork (leaf 0xe21b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394568a5)) (leaf 0x1c22844e899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122814)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fa156caad12420ab2157cf170c023c62156c8db12cd0aae55686e11246259a154cab10b12155a152c85f10890a862ee841e853f2c14110429b99f2343214ccd410512350a147c52d157909fe5548219160e07ba138c55116721552137cef9022e3bea136ce5908a6396a135cecb1d9a27ec4fe810684d304bc553426787c616e2132ce311c85045674881151d25093678d824c84ab2aac3738848849f16441d8423384663c92126c2331e45092e4f589e9157d09265378a69157d091e552885f0db21c52121c591076509062e685ba847f2ab4373896a8477108c590842484732aa42c881ee846f3b2c2898ecc846b3c3c2ef8f1084673c7c08c8f20844b206c40c80fe843308945544217954a217c1074215924203fa109c1190c1108462dc8ab2841f2a944c086e70e25083624c855684132aa40c9858b02b507861b781e0840f296c51f4205830e09f20fac451089a040a0f9c44f0bd611020f7c21f155107b64db89b901fd07ae5398ab283d31c5c55241e792f225c455f41e58e362a920f0c36d01f9077609981350205076e1f783ed01f9076613e8b0904f1075e1f583e901f902061dd83c10205008e0858aa700f602040818023005604ba0e8cf411ea105760ae8da6839f05746d241cb82ba368a0e2c15d1b41070e0ae8d9e823f047c65e41c1823e32ea0dec11f197106de08f8cb6836b047c65a4131826232ba0d8c131195906be0988caa835b04c465441ab8262329a09cc139192106a609c8c8e834f04e464641a58272322a0d1c139191106860058c80833f0544614419d82a2309a0cdc151184906660a88c22832f04dc6034145828a2fda0cac14517e9051e0a38be882af051c5f3412d97b2055c0968bca830b055c5e3417395461a1a0b6ca9f0ce905a655380a308fe04920b2c589069a0eb20b1c7570eb22afa0b0c10b0d56243c34f412982522a9a0afcdbb069e36f20aecd9b000236720adc21b15510556042807a82970e340138394827f2ffc0488c00827332140868c868263328c6528123832a2aa2090cc931602325208fccb1022632ca08ec6e9155504166388c6f18862be462240cb98b2041462d400b801631ac62c8c5b0222002c0a7815118d6032c60c8c291876002c0a8813718d6032c6368c5118a6310c6228c37184e056c60b4111985a2bdc61740cb98b631646078aeb1821002e0ae80cb02a230ac0a78c1d029630340a28bfd0222047c0908123026204740058f4f1e9a2e32005c00b1735047608e8ba8826304e45d9412382622f02090c12317a1047e08f8be0822304fc5f740cb82a2053c09b8145028e30fc6208c2d185e30a460c8c1b181e30446048bf717d20444096812117922f2c5e28bb901962eda088cbd917a62f54088815482bb05440a7813718aa315c6218c4502b230ec6148c1b02b7301c5ff8ae3180105666228c43185a2bcc617415782ae2ed40848bb682af04845dc41558e522a9a0a8cc1f021e30820a7c1370296302a09bc14f02a204dc096812117b62f745ea8bc917962f145dc80c9176d05460a38bea829f05145fc414b8296051c09f8bec829705145fd414797c6000c5f2414597e2042c5f9413f823e04dc5ef411f8246047c5e741238262048c5df4131827204c45d84139827204fc7a68f4b171504fe0058b98827304745d34137823e04b45e6411f8246047c5de41238262048c5d74131826204dc7a58f49171104de0058b96826304745d2412d823e04845dd411f8246047c5d64123824604b47a48f47170d04b60058b94824704745d14121823e2eac09081231e8a3d0c5c1412380162e42090c11d173d047e08f81211e8e3d145c2412180162e4a08fcba1023b2a845ce400b953a2e3a004c009168e002a08dc009168a002a08cc0091686002a08bc0091682002a08ac009166a002a003c0091636002a002c005159e001a089c005159a001a087c0051596001a001c0051592001a000c001158e000a086c001158a000a085c0011586000a084c0011582000a083caa3153e2aea081caa1153a2ae207fca9f15462ada07eca9d15422ad207cc00b1536002207bca8b001503d6512800a81df229c00140ed914a000a075c8a10005039e44b800a81c3225400540df8eea000a06ec6d3000d0366365800681af1a6c00140d38d26001a068c691000d033e32b8002819b195400140cb8ca2000a064c64f0005031e003864900090316003864500090306001863b000102e60018637000102de3108008816b187c00440b38c360022058c363000902be1b08004815b0d7c00240ab86ba0012054c35b0009029e1ac8004812b0d5c002409386aa001203ec353000901e61a8800480ef0c6c000407586260022039c1af000901c60d6800480df06ac002406d834e0012035c1a5000901a60d1800480cf06840024065833e0012031c0b90009018605b800480bf02d4002405d8166001202cc0b10009014e0578004809b02b4002404981560012023c0a9000901160538004807301e4000403380ea0002018c073000100b60378004805701b4002402980d60012013c0690009009603280048047018c002402180c2001200fc027000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0xc8418f8f348643067c79e426f84de3bdc1908eec84df09bc780431d863a3bd41908eea863b09bc77f41cf839e0c8c74741cf822a3a6a0e5c1cb06463a320e5c1151d3107160e283231d11071608a8e94837b06f40e2815f1b8d07161938dd4837b0c946f141b7836e06f40af8dc4837b0c9c6e941b7864a37820d7c1af036e057c6e141b7864e37420d7c3251bbd06b60d681af02be37020d7c3271b9d06b61928ddc82bb05740d6833f1b1506b60038d98834b073c0d2833f1b1106960038d968333072c0cc833f1b0d06660038d94832b07140ca833f1b0906560038d92830b06140de8111193606ba0c2c1c9198d055e0ab81b7035a069464c41578392331209fc199063a04fc0ca8157030a0caa020c67100822a92177c4af156212944d78aae85b73bbc2c98ef082cf39e42398e7a821b04340e6818d02cd01ee08580bd013a01ea16cc28302ee0b6c16c42c985de2aca161c18705910b064f489eb05860b02209c12f111910462218b270889103e2238ae908811036552871516a20792205caad12ce2d744b7440783f62bf40fe4405908e2aaa05dc10f0175100e27e8ab0822f045c513440193862aba1ffc9e115610ff64ee8ab08237046c31143fb8e262a921fcc71515490fde4248aaa87eb2114555432980020ca21f9c96715590fc64b48aac87df137c55743ed821a059a079c0f3154903ee07d8aa4805f0424017422184422aa21b2c00506c90fa62738aae87bf137455743dd89c62aba1edc4e1155d0f6627f8ab087af141455841b3822606ca10ec21d15510f56086877887a7259455643d1938e2aba1e7c9c9155d0f3608d8a848797290c55943c7947a2aca1e2c84b15550f0e4df8aae8757291455943a994822aca1d3ca3f1565049e0938aa6824b049455343a582161a7a1d1c743154d0e7e39c8aa6873b1d04553439b8e7a2a9a1ccc84715550d8e4218aaa8013002431741a78a2a146c55e4147955e284417a82cc8223069c0888c7918f631c4637810506c6044463c810518de31c463d874f18b6317c6248147185a04746174363954a04ec5538c5918be31240a38c2d185e066e37c8aac82230d8c0cd8c5b18b204440cd8c5907360d8c1cc8147189630c40cc831d027e06540ab832b030a2f0c56a8bc48737066c62c8363154a31146248399028d04466218c490222051a1cccc2d018630ba159caab10be0aca1b9c37106e603f21c4cab10bfa2ac40c98120870f2a9442c86b303d10e1655481cd031a056a1c1caad12ca2dd4165437d9552061c114821886f3128c07e412b82562a9a1b5c02b02050cae1958bd68337066c6314235846a3c521b3c2351e250d8e0cd8c64827f04fc601431d863a304a1b0c03d005a0e3a1afc0a3061209ca1aec25f1606098a1adce0d0786383a1acce5912a2396a1abc12f090a1cdc0934355955a2604156896711ba03fa1a9c38d014e0e3a1a8c37512cd0cfe6c0812f1afd0cf66a78d2d1a690c3e4be897706d20e32111c39515a60e420d0c5fd013609ca0cec2231551065e5298a4d157d05662ac8b2b0aa1054655681e70595053e55783390bba137a09cc5fd04e504de140827a826329fc33b412f955604bc1878aa8825f221c5534129955e127c2b384de8243165417f411f954e04a4574812e8233113c2258abc820338341e78e0e81ab2ab44b48b7712c9032e08c8aed08561822005c121067a047c0988145194204e40ce8197001604dc0a78151190231bc6418c2d02b2032c6178c2d18e231bc5ff8c0101aa1c0455240cb980e306c0658c2f185a31c46378c0f1822040438f8aa6819730a460b8c27187a31440658c66832f065c61b81a1020a31320cec1a1020a06746288c690016320a19ec1c91995048666e8cdb067a0484666433d828a32740d881c103530724664414583520cf40cd8c69028a0674629433d98fe066c6318c5918b631f46388afb18dd066e0a28c4f189a05640a3c12d186505160968197187104b60cd833d067e05140a3832b02590cfe09f8c04867b0c7460a432b95522f5402d8bd2800f36340038d8e864f37240028dca864b375c1ba8dd886473a142408e8686433b942be8ee6846b08d478882f51e1d08d611a8aae863f3cc408d8f32833f3ce40048f3a833b065c61e819f063a053c60c4197833a0c7c09f8196863f0c7460b41c9997e07246604189831208a4111431d981e0294608421f98de31c43b38761020d086e554821b00ce087a18dc10f02050c66559890d05dd0c5e76585271d990c561ef83d502050c4e03483118136040a183c18b05910c1617a8aae860716ec5594301887a024c22142ff869a13f217ec7a715550bee4888aac85eb29642e78ab285e71d2408342ed872a052c55784e709be02bc17642ef94aa26a452242ed80de040a171c5610ada2af216ec71915490b6e572826085b30a0c0bb826285af1754143825e85ab143c288810285a712dc25a80fc85a312041db40d9954e1cf406c8738859f02041c742cd93822aba165c96b15590b26141827a80d309cc13c8069058f0a1408142c585da2112161c7630eca2afa160c9ef13d627a44f681070eba1d7c55f42bf9d9627c476642bd92ae256408342bb84ba2b7c13042b986ea155a15bc5f50b7d0ad6554824f0b2208e41d6821b00fa019c081421592460852159caab0f46206442242b191b6)) (q (ReplayFast.packedGroup 6 0x159c1c6458d83f201b40fd458786660e52257c3e1069612ba2bfc0b1020504ee08281ab0276316229ec53d083915f604785650bba14f6597841e88f70f8c230c5cd083d07464c2898b157d05160e88ce11552333428a814519d233f20b3c16708f5071629e8167038904560b3811488a7074422941c38a16070a0d7c50b035d06de28581b688ab142c230418583a206120d1c1d1028904fe09f81d1034504460e881108393074409f81c8800f04fc28581d1000d065609f81d1032906d60e8813f036905560e8813f02a906ae0e8813f035504160e8813f02091126005845485b70b6c224423585b608d218ec2db06390c8e16d8322890b14f424244838a7a120a0e5c1670395073e0b38e77039d15ee29e8ea28aef14f4752419183220fb22bac2991a9915b641a8833020d15ae2c5818f02b5087610e8b11043107de01f82e503ed159604785dd0839158e55985f50b75157e638874f18dd055e719826d02ad15762fe819304e9098e0bf878904c5070624781c101fd15667688ed3057e3af475f4553877a0efc55e455181020d0c1db454f91ba25dc1f9454d8ae206e42ab4549832606722a3c35b1c35150e1ad8e168a830b6c7628527091a08d4191853f84660d9c126853a8a4727c42918ab083832abc52a88b10599002e0e881c10016145466f400b830a002a29ece9d05de3a7a0e8cc9302fe325209fc1d1008604fa29dcf2f033d14e6558834d0b12100a090c121156114d65038a05020d146628c84f50205103e1a2844d081d04ee638813b18dd141655287490cda1414299cb4f07f114b63a5874d157d14162828aa48a53100c1eb834500e6040a293ced11da608dc75d8ebe82af38ec096ce4d1cbd0416096810502ad149604584968a3f385c28dcded1c011466045845104751456679823119e9117672c845d1cb5143e7578ebe853b022414e835c857b04d455341539cb20af472d414d98e231bc0a6815302050f561ea80fe8a1b3944731450b9b520cec6d545079a4234d2282c66d0e920b72182c5e10609140e2fe819306bd140647788f1079d137e55784d309bd13f62b8803f071913ee13b8b0504f113e625a819c89eb0cdc226842686c70d8c5b383f689e30a0c0c3827c89d706fc07e44e78f4a1e8c07f44e5825e02941cf44e3850a026c13b44e18dea2a944bd86b10e8e217c0f444df955e0f3c1e888b30f0e041a26ec9ab135a03fa26dc2eb1579135e2fa8601078d135608680fc89a727b44f7810689a30bbc24c84a9155e295c1d342f58b4e0bd225fc12f07ed12f6116803d080d09f613d8aed04f90a7e554829f03dd12ee2e682f585ea0e9a25cc5531622156a1bcc4a106f112d617b830b157912ce557817d0af20ce40a78b3707bd12c643d8853080912be1968328894f1734043841e848309045594495806e1252198c331065112960978362893b21ec42883f6893708a411681f485e30bc41fb41f78af205f40fb8b0b03f1125e114822d0205125619c857907190bd617a85df155d124e01e822d03f9124601a81d3005d0e9637683a4891f26c44d980fe81df03ac07783fc887709b473144378ace0da42ab442b9d5a3b020e2cea11cfa0712214ce5d1cd9106e71b8e4e883338dc72444179c2638a220acde91bf90c966f48e028387070c192433f9a8e356a195cd471ac107260e48d30864f347469841d79a3a34da0dac1b51a19068e0d18cea835b33446754195834633920afccd119c9001e003843b1c95001e00384371c71001e003842b1c55001e003833f1c29001e00383271bfd001e0af8195035a001c6d8415f82be37aa0cac1d7032a10a46b941d783ae106c6ae41d783ae10646a441d78392105c69941c98392105468f41c9836a0cac68741b582aa072467d4155834606d4673410b8216003c0eb8154834706ac0d18cd2864312044cd431f93421a3a137ca210d1906c6540868a825b04b40d84157825a317c0ab832118ed06ae09681ab063e318211ac26f046911262248234891b3b2476b448b9d8e3b5a244cec91da9121e7638ed4890b3a9c75c44839d4e3ada23dce75039d11de72b8e6888eb3954734446d9cae399a235ce551ccd119e7188e4488cb382470f44639c163882230c1bd1be905766b3815c88bf35a40ae445b9a7a354222bcd3f1aa5115668a8d288017002c68341c1801634120d8cc5f035504b60d8812d186906c66188c4a833f3ca40cf41a99e523cb2088c11119dd06160888cec801704440058cf0828b061466a411188aa06a40e081b10222051464f4455830a3362229c18519ad067e795819e84673c7411942359e1608d21b3cf0706cd09be771826e88933b84137431d9dbe0c72191cedd0639073e74181ce83973a040e541159cfe04541918e8a822b045474b443b9c6a10de713842b9c220cfe6fd832782be379a0decdb7037906de6da81b6835f36cc0d743259b5e06b20afc007064a0c9c6d6815f1b7d0c9e1938dcc864b0c946ed415d9af605720d2cd77034906666ba8198838735c40ca40078852070c0038d6f067e360a003c0071b2110a66ac841b9a8a106669784179a361056685832b99ee072667181b58346333a0d5cc7502ad068e19081c9036a06ac64b8c73034507260e48cc28643317418fcc31188d04fe5e2813e83a32f0c09f419f83a2067c18f8f36833f067c79f41d183a2) (ReplayFast.packedGroup 6 0x8ac0ff46998452080a34bc097024d14fe239838c8a6b0abc11a853e89cb14840878534860f0c14047853c8317062c141830709ca09da2e7c5fd0b9d1a564c9864486570cac0cc46939566295c318443f8902265c21f469187522dfc31e468f80c200ac056468d8af20e2a31acab3121a18d2324c17d0c910cf669d833c8d1704bc1fb42a783d22d2c0f242a3854e0a8c08145759a5a34e42ba43dd87d22c0c1ee4687807a0f042894683807a0b3a30bc6031d8513ae2388616879f2abc4f683ce838f071c2754681882a19fe19f81c28cfb2abc19c85c907d116061b48553157a16041db467b86720e5220cc419038911162228aed088d19de6a082931a8519d668c82991a42100a2bec4710af919ce23f805702e919c62fa835e82eb16441b483ac821b05d408641ab8cd22a9c62c855f02a904ee33481ab027519a66168c2f0185191e6918d350c8d199e2948e048ccb17d41f185cd04222cfc1204663901e204407f465f82f609720d5c1ab020a157c62d45558ae2155232ec02500560e422bec3390af9188616e81e90c42010c17481f88b370d342fe859a862b383418a8e0e8cb706646a58d5e8cb30f8407e4657887a2cbc21f465582ae0452329c17107dd017620f805d084d066631181988387188c0e141a58c46069222fc62308bd0576311815c8b8b040c0fa8333084911062fe809b088114962138423066614922e0c5c10b8a15da328c4990c9f15a42ab404d888e013421e464d8b2209c22a3ce070a8d081e559890d040d192e5598919078d0d661ac8e468c93177412d4523860a295c12d45218a42148c08146478532352a15ececb1d9a27f415e464590a6218455f44fd88e625dc27e4643955e04a42b3806f80de0fa2121c0810485173e55881930b9d012604b80488b5b0a0c0c585ac8c830edc56d83b28c7f165402b83ac8c7b0f9c1e346239ada0ba46b5411182223384674448f9c4a0f9c71142bd9d960af476643d5891e0f520b0c6e102c10f0e1e18b7d0599168e36c8aa683230c142d183ca817b12b40c8400d817a00321e8caaf08022dbc1e84577845e08ac55e406382060b1c04680458c46018c02280ba82432ac40908595069a2cdc1ec450b9cbe39841ac8e4708310f4e5568919132e0f4a27cc42515ca109a08dc5db0235115e22b8d2d1a7112165578a570599120e1f38382889f2aa4227844b093613e20b3c1670909073e0e78484835f073c2414199833206ba0c2c1851a0104460888d02890b15dc24241bd8aee3ad20dbc1b70a1606f46fb45b9836e37ca294c1b71be1072e73981ca856b14a4558411d8b720ad2062c0c5023918ee1b980fd06f20cc20e0c1c1155d15ae240847f0c722a9a258c1cd0ad5127624e8aaa895f12c45554491956629544d48a3e82170dbc248400d801a042a1b6c36d095612ba15ec5310579087610e8aa886c70d8c55544ff956201f405784fe835b114c0d64639955a25ec36d82ca8c6f29cc1d5463594b60ea2319c4ab095a03f2318c813074d0ca616983288c5f2954559462d82fa0962315ce710395047608e8aae805f015401740418cde01041c6411d89a61e1c20040c381860474552462982ce120a313c2bf156118960aa81b50536145466f42698ae2154c289405b80b62aa2095c97b05950126553812b15b609a2022c0450092097a2bdce5f022b15ec7378114828305043a78aa680c70174031825e8c47014c02f825e8c432a940f48b4905b9186e30d83568ab311cc4bd83390839053600d801918e231bc0a68141154a157c553453b955e3aa47578ec5091a0b6c119853b049a0d9c2ac83228c33014c30c461f94c60f32214c23704d62ac20e2c4290389187655685a705632374158461b80ae2aa230cc05f04b908061008ad703fd02b6056810280b3096c02c8260880734d46a5413b954a311409d418983122aa21ebc22d04050b1e14182c6812b100c04a83d68c2f00d41c64615955a1bd4307461386d205922a7caad12ee24342a782ad01fd183e5568919132e0e0a306c3b316460ec2198c34707c20cc2304ca7305910c5e556890d12f60fca147cecb1d9a0c5c147456d9a8215b46a1451387222c741c740bd817a02fc07e42bd8a2614bc558810313f60af21b0c35306c2040a303c473059518167318ed11ce23b0c0e586038aee3aca2ffc0a30b6917de0df85ae8bdf216c50683cc8bcf2ab415683f311ba08922f2c3330205178658e84228bbf164421b45cf9562162c20145218a4227c455845c7866e0a922e1c12515de049a05ccaab0dfa02e22dac44316461102152c42715c21082060caab09ce0a9205cc0c1017216d455545bd80ae093a2d8c5b1155d16ee55380a3088503ee55480fb0b732aa40278591076200b411c45b7955e29544d485b08b5f15c42d745b590ae139c1fa45b385a20b2a2d8c40116be0f3a22cc00308b2040a2d7c03f03f10b3e1b482ce857b000c083403b8dce1bfc15e803a8b5b09ec57382768b57015c55342219552088456c819c8b4f2ab4373898107e503ee02b82b480772a9401d847101f5168617e85568b3f1bd45534217954a19bc10b459d935229cc52342bd8dce1bd415e8aa48a23028c093424584aa04bc0f7419b82f2144427440c38186066c553423d99e633d411e82450205166e23f80a308790bce3a382f28b330ce455745978672))) (q (q (ReplayFast.packedGroup 6 0xd72053caad0dea1bc45598591058a204c37680bf00aa029c58f810d066a0cbc2d080fd058e020c1ae82e9073204bc13e820b086d029e05f805500ae016c2c886f115660b14556881b0dda24341c4833b155e16dc4f589e90632188c53780a7058e0c4427d84e70136028400086f70205029e4f489eb155a1bd403c80a705a216cc0a8897910f60e6c06c816286231bd416384fb014a026c08184f1025e101434a839e817f16443788ab3058a1bb4409838906760ecc3068377077e0ef42d081e70496022616384f102060c4c04485fb0bd602fc1ae424b955a1bd4097830b05ee101417483110bb21aaa0f3cab3155a1bd44868aaf0b6e29544f589e9063229bc25781e704950b1655686f50de22acc48683890b221b84248830514b62abc58f83350b420b14188c5910d621bb4022c2c7008a040a0a1caa70c8e050a03ac4f1066a1bb430683ad0cf20c4c08183bf077a17ac21c807f157a0c4403a835c8623028427886ed075a19e41888103085a01fc05d470389ba184c75d843a8a5b27fc29640ab81561c0a384c12f0dfd1c1e02783b08e0b2acc371470380f20f62380c481047d182655989090c111bfe42f86d908090a2e14585528dd70c24104464f8372193a138c2fd04e1074e0e986ea8dfb01ac03982208df7145436346f9954e015c18483cc8def13540b580fc8de73b6419143b380f2029c1d94045811201122f6c5ed15791bc63788b3f06d216442aa46f186d216442a6443586d216442a64431886a10c41d646e98bea08420b1c9e913d6058a1cfc05b00ae0e7a2aac1b90aa90b8e23c82e28cc7215c33183f485a301e405382d0880734842018198877301e405383b880932a9c09980488d630a0c374464580f2029c32043cd954e11fc358424b93d227ac55686f50596264c4cc824b0c8a0f32188c2c306211bbe376831286230c4c05483108d2f1a5c76546ed809e0f0430644e1954a1b9c42f84e10cd2134a375c1cd01f90f3650783cc8dd305ec15d46e5858e13ea371c81310ae0f12370c3a917020e9a1e2c3f516b60f1236fc8590dbb1b9c1fa41a59a96069236bc17702051b5634784108d3b14a434e41b1836205ca336caa50cda1d241fc41438286040a369c66d07f1059e31581668d93386c23345af85ca16ba26ecdf906b61b220d4c56902fa1774274419f8352067a0dfc5b91c0902f60df80bc856f17341f182b6859b37e46f78e0106b61a8a07fc0ff09ba1e04166435f8bea0d7a350c10502bd1a7670285259c361a4221dc69f0875117e7298e628023006c04b8068801f11c4292400d801e004400641b788be06da0aec15d036d115622f84548467057422a41a9846606a2233c69d08cd1a7e34e8e408d231a7471f4185830a1a82088c1110d4106966b281a48d1733fc34f426784ce2aca334c6691549173e2e78ab08ccb1a4455945ab8cca2aca063c481132e16ac1d840c5818e031217ac2ef05e915062a08aac8d0b030c34544b189622aa20e4c05b15461a120e1c1c903851b46041807a8c3f262430f46cd811a02ea272c4e51d951a5e4fa8ecc8c8f2a9c0a086968657352c195433f9a5a191a14dc5f50d49075e06680fe83970a6c0eb41c983920a6419f412d825a072a0fec1ff15a207f20a2c1450d3d00b6016844687d331c40a18c6e87b72abc1f48aff07b505a60b48aa686371b340e1426b9d963b3413585310a5e0c6a2e1c5c3154d1ac63588aa6824b0c2409245c381460c242e146b5806e0e42247cec3091e12347578eab057e1ad2149cd411a860a5c14980808d9f06f4761417380b605ca366c6bf067d1b2e6f28df906b61052364ce010d4504de17b81368317358c0d240ad9d961484766404d8b5a062a016c04d005a02b2363ccfd0d3d161e1dd85868d8b138c29042678b9a099a351ce170d4505a6184816882c7058c269436587760d921afc18d06bd13962728ecc8d87097457e825e8d830a6c69146bf85360c9a340c1f50621105e34084168d7b37bc70046bb9c2e1a8c71d43c99c1a0f2470745438a861a8a35cc249148d0ed61a083bb07691ade01b81f88623111c2218341062106666af819888ef040c0408364887b0d1c21e443b9ca211dc21d86290c56121c3018ec30d6b3b4419185348cf30a14163808106820ed2013c22d004e101a28fc51f0d450e4e1ca8ad70725139629785310205136e76584e51d9902fe17084da80a3014405f810a836306c433c46b18146170a20ac415082d1ab62e18aa68c632acc52d86308d57174c2a946a99a820a5c6a146a589e20c4a334c66b0e9210321eec3dd155d1976179840c8a3f37e46f2835b0a3d18964bd83fa863b0c7429a45439bf237bc700854288b3043c24b41539cb2396c22e845902a50f3e55788b5079d188e30085f5059102f60b780bc8a7f18042f983aa854735041518d42854f0a9c29f81e886cf31bc0a6865d020509361b3824c8a83241c4cb86388a7734243348624855f0abc29d448f855e150220bc48f082d119e247846684cb123c132413f8cd204fa0e4c6691a120722003c48f1a1219a43118006832b19a40ca41b58cd234240da41558cd20552082c66902090a6e684829a88933424224400b9a12002c68a8d2a84670abc119424d855e0932351c48f1c591a866848d128d3f3424688469d891e38ba057c395029602bc163469b85be) (ReplayFast.packedGroup 6 0x12ac2e740ef9da203ae191853481132acc48683a681072a9c04e812480db21642ee808d05d218b2032c06500da088203ec2e902fa07e2039c8130d8501c61f3840a80d32acc539864a80cf019c0388274808308b4027829e80030da4085800100820bbc03f8aac8083042c5598001071205444868aac8057139c371400182162acc000802b0b222ab44868069154e015c039830901062ce41e68aa510be25ec380807d0b7a0f0416380a3024e13c40e08081028617ac2fd813d00a610342a9804106b9020e2c8854c80e7030c0348aa700ae05a2034c0ef0216000424c8ab1053234642248d2d08b63aec0758ce11db2164413882fd16ce2ab437a8ab3121a39ac781802b1aaa082c40d81631bca37e4376835b0466119411282991a321124696845b1bca08cc1ad8df908ca16443768b3919c22ab41118207077a0eec1638089061231640828453022233a469286fb0aea19d40c581990a5237b42a384dd08ce01a4187803506f2020c05084fb0bd605d425a40699672088c1de82070b221bb41dd808906160b1c24c8ebb05de2acc556890d1cd63c0c1658481132e391c039830514aa01a475582eb02ca10ea039c3ab011e18041ae82eb00e508965528c430cd215042b5813b04d6391c06c8453058e04446748d250df615d433a818b033214a46f6854709ba119c21d8eab099e13243118261038202d4185807284172ab437a8363021603ac00080ef05de2acc486820b02162acc07782ef155a24341d386f501d61e8c1c1854f0e5e24c41d2420b96ce12fc26b8b390056164410585910dda088c10383bd07760222105caa50ad60702077c0eb00020bf42ef40eb955a1bd40858ab3121a00042c8822705de126407580ef044e0bbc0858aad0dea2acc486859112ee0e0c2f38481094a135c0e040ef844e000459c802b0446081c10540eb954a0c5c4bd823f0dda2acc4868aa50ad60364163899913261c2442f86f5095e01d437f8725038209f42068601024619841d5822514a2292c07580ef157e03d41ff42278b221532105c3c1077a0eec125808882eb0bac1ae40738b22036437681c1058e2c1417b84fb09c60284081837900aa05d41d8829f085e154c03985d30425070627880d90ddd04e60c9813882cb139414782e1053901ae0bd806b07bd02de17d890d0dd1010605b804082c720642a7411392ee0ac4205410b8002127c0dc85de80df01bc1f7407d80fa16f2035c07300d6089a071c3b100fb01f41d640ad8686142203ac85f0db901a6358856704460f041dd804480032abc2c882c515660a1c0348aaf050e217c10582c515662954781835b1d52164436c800105de2ab4735854112f6243403f8e4705960e9c1d58d2d1a3215ac3008df90dda03644cc881b0bce0a6422482c71bca116c27d8ed9014a028c04d8c59015a040c08284f108a604bc38481111aaa139c692823319c222c469c846519d216c46a686fb00ea0b040c58675074614a40cc805b1c0a37b470d84670e0501a65538057155a25ec48687010b7a0eec0b2806900ef26a45584001850e1b64557885f04160b145598a550b222ab44bd890d059615ac37680d913320e2416389a905921244171816314d2206440d811309e2029405180a1025e1c243d285a109ce01dc2b98001079e070404782f302fe098c1d184d501c6016c08540778f4a16842b98076850f2a9437c8aa5155e0b145598a550b220b341778aad0dea24341d383ab1032206c300854f0dda0a1c188834105a20b8a188c2c5155e2a9416682ef155a2acc52a890d074e0eac300881b0dea20642a782870056164437682d105c60eec27e85b285c70b1c081809b02c50b4655281b90ae200fc17281770d310a1e2c886ed05de2abc1628ab314aa00ac5588075032612b425585b109c604dc4588225021203f405084fb04e60a1c14182c70616020406c82e304450b362c8854c858b0b1459f843481b30eec06c42c58b221552151c26508d5082e507861e840f15841df822283cf06e424b82268203028437240d986820eda05fc6a3059a0f2408082a30cfd029e184838480ef2a9436c8aaf14aa217c3d184e7038222c43c287b30b6201dc296840c80ef2a9442f865c80570da4378859100560bbc03b8aa700ae11fc1dc8aad00fe01a455784c70996028c18481270dda13c430c810280d32ab4559890d154e29541d5860101460c24376806880ff2acc409820680ef1bc401582ef0b220ce46aa835b1a5a0a645598aad121a18c468c844908b61bd47358f0306762abc7548a550b620e9c1d58819103618042a78df90dda3794119846500ea182415f89d31c8e3aec76c807718b2041422981111a4a34e46a6818b0a52381470d8467087613746f681990cea1bec6748ce080ef028c184864500d101d6558834d03261b141ec402b8de22acc2c88389155a24340a8802b155a1bc4559890d07120cec2c880a7154a18e416886ed058e01d406c8b1f0b421c2413e820b0bbd01d62c886f115662ab448680a7154a1bb431c82d1058e15ac1c4833b0c1a0eb41bb80770b421c1438481e709e2040c18985df0ab617ec21981d300ea01fc05f402b954e015c23f80a306120ee409385bd00560b1c0b18aaf09e213ec08185fb0bd60ddc09e80530ab602fc2a941638c4613ea0a8cab31026296c37040d9955e13842db40bf816a)) (q (ReplayFast.packedGroup 6 0xda420f8519010a074c31d803500aa00bc342821a8bdb023c20f45e1850e2aa2282cce1030a058c2758d550a0a178a0aecce1030a05142758d5502ba17840c545a588ae16922f2c15d0bc2062a2f1c18b02b916962d2815c8bc3349c2ba45d998b204140b145d3820a114a2e7c471066614f22dfcd55046616fc0c28ce08adb34b414c856c8243064c09045bf9a5a002c14c845a8a170444275c00b1a4e115a1e5c3050b96102a03bc3cb0bfa01da1c5c4ff01560e2a25cc57703f912de55689810dce113a226cb39089a0de2252c337094a1082087c10f09c9113619c84ea87db11342e340098b1e00221b1c41b0a1505a6553805702d10606097836282d705ac0c084b707d90e7e723815685ff17c417f41079c66106c25c40c5955e295c4d4839f020e2dbc06245b78a2a2aa2257c28508a212ba2d9c5cd04fa12a42df45b19556000455442a1810e0a822d7c2a9063114e6559807f170218d2299cab10c6614e216bc08f05ad0b7629982dc8b5337e41ad846481df180c077437184962aba1a3c34706e20eb22d2c575031504ae0958aac8ae72a9437385728b4318042d483c68b3b13ec59f828685572604155440583ea1014081419d833a2aa2253c3690dd90fae1f584a688c7118c6fc8e04887b015c2c883ac83b703f40ed843c82bf04ec0af40f181e2047a223c5710aad01e603c80a9088d166667486c68b27295c2fe8ab113520f2a1b2c01d002e0d922b9c62515490f0e1e18aae8adb34e46a645498a920c5a183ca55060d15861f385b4889711e422584448ab70f9c1f186648a6b1acc38e40198136006227dc59106d215521f7caad121a04aa0e8c1d10cd90d960fa833306c90f2e30085f5079506760c38229033907ee01e822d03f50aee1f78ab2831f0b642b882bb0b0e040a0adcaa900ae2aa40c7859502b513a604085950e0e132a227c3f116f20fca1d1caad130213ea1cac2ef156601a448c8534840b0a0c102406387760f0403141918c0206420b2c1f502c905ee0bd84e8872325d41d14223872a11cc11141b5889e06d2111c3910086088c1fc434b955208b41a543a39306257c1d143d7807a0f5a2a8c57106d21a1a2a7c5c90a3115261ba84ce865324844918aab09ce0ca20c6c18d0ce1134e1828a570b3214f2200c33b06722abc26989a90801151e0348ab08a6b1344558452d86d21932001c6a9000500ae0158aaa8a1315c4114840681df3b0c24480ee841b159c106450599c206140b18d270ae91246082813b18b2014462142b5921a1242085caa91562064c2c5810b0136074c15a42a985de26a415444fd8ae20de40be86b689f70ac41f844e1803600741b48081068616243204219956626a434940038ada000c33b8102833b2aa40ce8add0431137e0dc85ae89af0f8c1d3404b8096047a26ac3050b4a0f2a267c47f069a18fa265c5510205011e02384fa853b0a7455743ef94e60fbc5b683c6898f045425cc26d1cbd12be04d86cc80c32a9c2fa80a306120c040938061020512ae4098859097d129605480b107bd1216554858b0a91113e02181e486df0dbc24a44438bc617b20bcc179045207f212ec5dd04b9006600c801307ce07d42da42a78cde217c38e40658dfa01941ef4185830a33cc08881a3199a2c5467a416d808605b20a1c74f028503fe07f8aae836b0a9c5524125836a0492089c113155910ee3758aa880830104554404980922a9a13ac275155101f642f807c88731b8c555407580ea2aaa21ac6e9156510be36f8aaa8823164c50f440d95660f2c5bd83a688172914559407b87d601ea05dc08b01750436251810c878b0f145554405811a05921f7c63715650f3e00b801304790f3600e801904790f26097827287730ccc22684f887670c242cf84be874b17ec2f585768747065c35c414f955e05f42bc814e873f2abc4d48a5709bd0e6e2b3814a870b26a431b43778dc22aca18ec3390541096e7678f030639046e2b7811a83af021c12d40df81be075a0d9c283045206ca12cc28504b10d764098a5707950d2e02781ee84bb023412e4259811a0962010c19d0042056a19fc08d08a2108a197c4810705051e2ee814686532aac40980b90cc50c6652a80888623159c24f84b8861f0f9c48684f885f70ca407e407b810a01ea17bc5670cf50bce04686c285db0c142e683ca85c712041f842e1954a260428242b58412067401082b4833326a45574125824a066216fcaab155a1bd41c1873706c50b46199839680930c2402442cd955e0ce432142c995562ab437382b300ea206c1aa42c58b5a0b0608180810686190215dc57100260054341429f88e607d40b28427011a179214ec78909090a3e25e86d70d35079e0c381e684eb08a413a42878b220da42a6427d967e2aa42c883690a9909d60c3819c844f2aa411381f482e32abc2b48653155d04a655781710251003604f800c84e30174176426182fe1e240ff424b8b22193a112ca570449089e0c3844e844b24642ce420b955206e42c88040840f0b7c13041f98b22193a0e0c58b0a99011617282c7008a05dc15d40b7921a02dc55940a79552164402b80a682eb0fdc30d406180c2011c22141658bc210820b1c4531552338467486fa82672a94359897b03d102ee2288099026602ea0a8caa7013210440308126824b04ec2298ce90d8e0cfa085cab10696) (ReplayFast.packedGroup 6 0x2acc2218240801308ac1178ab3088604bc1f884810012184459f85c104210026115822f1566110c00485c1060501762c886e7001e11cc018849b08d211bc1d2806f06ea017413e812f1616016c1048ab104521834040809b0b6a0dc4034406f805e0fc424087330b750176018800f08d211bc1d28229045a11cc373805d0b220dd42aa405d805e0fc42408680807b0394078403381a61b4a018c05b025e03a2011cab313520612007c00f156617340118031066608b411484048063008c24d84f8801f008c24d800f01a203240188a57006600f4097805b00462c2c104403d95620ddc10a878109f20ccc22c84008067164413e83690aa900c6011849b155e0ce427c4023825e016c074400f804600c412b800e806304bc02d80e88047008c0b58031045a08a4585849b001e171411d8aaf052e2acc0978033025e016c1044033956226a40c8809b04f100c6097805b01d1008e01185cd001f126c0b580e10dce21642118427001e024419983fb03ca125c4ba80d30e4603740a0876d0ede10bc13780cd02e5008e2178033037215c4011805b025e1734018842706660ce419d81ef0b06163c13f825304fa2ac42b881b9025e17d424883c304a20a6c3dd81fa806717342a7842f037204bc02d81ef0b06163c13f8ab10046107c211833b015211442b880ed086a04641778b3f04c100c62048859037215c402d812f01b607bc018854502960df40fa40318812087415b40238ae21b9c0978859155e0ce42e4854f093e05e427a812900ba0b3404880db04e201bc0f0803d00660214018868d03ca1c8c01140e9837208e206dc9810dce04bc02d8091041e1c7406d80e90e46047a0b5c42f03761b9c097805b0ae215fc55882a1030605ac177849f167e0ee42e680ed067e125c0f7858f0b06087419d82610232108c043820284c306ec14787bb053a158a129c3b9067e125c0dd8261063a0944211421d8ae211ec1f5820384a609442d282d283072acc10c89a9065206141dc84bd062505ae02d812f085e1b9c2bf8ab1054215c40dd88590772173419f8497043a07bc2c7858303060cec19c832d01da10d42118091011e021c129825107f60f5c101829f006e05ac07e41838772173419f84970ae21b9c42c84f908f60fac152809104a609441fd83d70406098414f8183006e20bc0f082fb14ae10b413344358b9a06ec18e8119051e1eec1e18a57086903b630580ec863b125c0dd87b504c20a3c1738118854315c40dd8aaf067213e424d814f02fa0c74150825106f2169601b82028aff06ec09782088a9f0ce42e4841e8627180416183128023004c00844a1955e0b54250431b9a5a0a6418d454786b61492201c299080514ee728860501d514d669a84618532196a077cebd05fe3944136846d1cc618a431580ee839734640e54107820e0452210c2ef0932151a152c08f08c105e621382a508422a94048847310b20fea02fc56902f1011e02f80468a530dd423983f28a33216429a435f955a1b6c307429581020a542a9407b80f60d7c07e43638ad205e42a7416388e2058a083c363020d14461f286588a0b0dd41f841d583aa2aa225ec1b90ae212f2269c4d306310d0e272848905b6067c12683231da23b0c75d82d502060d0c23b44eb8506197a179c28505e50d761ae84d39bf2380220bc2ab082d133655686f507a505c607e837902e10a5604d85eb052a09e2264cab10bfa048455444b7821604e21ccc3bd08f20eda09ac12f0731012e553813500951286557849907b901f62b4807c804b125c012810286e30bbc4d48370804b0094203413b82761a2c670815e89230c1452b83028397072c14c865a891f2a9c62c855f0329119e0de848f055d118e28a86be88a72a9c1848510889f0dcc267442587c6109217cc2b50ae90a3617c828d012e09e2212c5f30b650fde0af86be80df19f4037857e87eb34b414c83a39a6a0692090c121156102de4868ab30b9602da082c1050d1633843504397889216921c2c00b056a115c2ba85e286cb16bc559413f8ba604fa1aece1d0d210c9e70e869e8633387423342ff9c361a7a17ac5b908c50b7e2dc8e0685bb14a423141118222349215ac1111a4d002e088800a855714ec19341ad8a76348a09dc13b0359073609d8452820b04140d6410b8142042a0b5c1cd02d50a9e17f8ab0844f0e1455941db85562ab20c6c3191565006648c8018830b0d74559416394b6134a08dca650bdd03b6173811a81af0ad455940b385ba2a9201ac34106c900be2278aac801b0034622813b08a604440b18d550069003600686e7155900360178ab30b7e37940068d55006a0614670403589d61792006c0b3028a21645548163020a316406b8035044e203c006880f0e6e0e8a006c39909ce03b402884b70746120405185f5031a00340ed4227806a21641fa83f70f461cdc1d140d781ae2044407861c81af0b7c2ec40b38df22aa201ac8591022035c1fb8727054e2604556402f95562ab42f08aa906d2164401785bf1bca2aa455685e10b220da440982ef007e15c40dc859d09f616bc34983e708e21bb401a84c9099a17b201ac15d14220a74047833b0a7a0e5c21280b3077e089a017caaf09461bb40178aa907ca18ec2488504805f0574409849f05de01fc25184a11552215c01782f51242248c37c802a805f0ce42388aa90b22)))) (q (q (q (ReplayFast.packedGroup 6 0x7346708ce90df6164455286e7154e316c0b4800900ae11fc05180650a2239ac2298657003e18a41a08597028611cc0598df90f62199c67a800280131644553805708fe0c2410d823908a600a43404005988607340058ce119d21bec15a84570b222a9437388591aaa391c66685150372057c360833d031606dc2ce8ab31e06204c12a8539025e0024719834b04da3b64696806f033a0bd40fa826508d600142ce8ab3102614e46aa8c43039a338467486fb0a2a33340af806f03721644552885904aa04bc1a5819d03ea3c0c3738569014a127401982190b260f9c34080191646040c19b85df098a11da019ce6b110a09b47238e33188607346708ce90df60ad40af86c1067a062c0058457036e0bd4132846b03ea3b644098aa50dce216475586290bbe0da419c82ef093203d475d80711cd62a940198df9024101c66f280791ca2398c315860306863b0c00d848d01d63b447658697098201c420240a58b3a2acc40981b90b222a9442c8255025e0d2c0ce81f51aaa145462181cd19c233a437d8ccd02be01bc553805708fe10ec05184531d76029475582190b261582052ce6b1566204c29c826d1c8e38cc62181cd19d21bec15a851502be1b0419e818b0016115c0db82f504ca11ac0fa8ed91e0618a405280a308fe015c55988130a722a943738981023e18042da865707ce0d042d3814311da02ca052cde51bda01e47288e630c56119c08a84dd02ad00165578ea9057e08642c983e70d0200642ff85b5090239ac18a8103154e31640528629000a157c0e1839d1bde1d1c3a4803d018a39446f28e6301f5048624380990a75047e55988130372177c27d833905de135408f863d11da05e208fc36907e60f9c213837f0b79046e145808081ff2ab44c9897307e103ee7548e470c56180c1578489022a03ac0ab8ed10d463b0c1928ebb0386166c62c40ed845203b207cc09b08a216d2038caad07ce03c403881970722264c16540f78612168c255407181e201c44ba819681eb1d1c35781b481e30f9c26b40ed82ee0b9410040e99bde1372073c35b082903966a182891a81038627383d5024609ca06fcab310260864268838881bb38cc136841881b725fc08d406186d20182067c0cf1a69035626c84b881a711fc2cf832e81a3204c559406f9a5a01ba067c5150d81033640982248193079c081402d8d820fd2004c00910261674559400386b63aec5588e471c6614947288e630c56180c2338ec3022a12341cf80eb0a3e3b447658ecd13f627f4297821f0006196c69a86c1005a0652060c0b107b502de3518326815311c4042854e813306fc2a340799bda00f2037c6c10a6901a669083a280c316442aa4043956217f4090400980122ab201ec2df06b900ce7658ecd0d2e10a44fc81d0806306e407d402d8afa310a007c35b0d390026373812f10b2016c004897b001e00b41ba88dd11b606e40198ab10a7201745578a67116e00c4391872d0a32058447480fe80632a9c23f804301f500b600486e7005a1ccc06a402d8dce00244bd802d007a05cc18f888f05c6216402d83f101ee00c201ec0cd085d00c620985c301ce04ca007c009001e00c439983e70c7100c6007800900b62a9c1f386e7025e2164339812b01d211fc1a08030801f0024007803d0dce25ec3918471070d00f600786e7001225ec01686b3025e216402d803d0ae603240b98689026200040b6403180d2125a007c5710372216400486b3006225ec373812f00b6003c39187330e5a14641c38161041201841ba8353071a0cec0648ab10a7215c40dc8639121601bc5578a6701fe0a6c17287cb03f501be5588539093e02da030c97b0dce0fc2016c0d301a21462007caa700121b9c030800f06ea2a9c2b8885900121acc01886e7025e016c037857110b200243598031001e0dd41a981b912f61b9c24082cb005a08b4097829a80df01bc114804306c101be097805b01d1018655985390a922ac2021c0990d5a010c093402d921e15c442c86b300621b9c016400f8012003c558853912f61b9c171805b005e01bc116822900c101be097805b01d101a6553812f01321ab41ab8043828204ca016c90b0182101a007c009037225ec37382e3062e00bc5598aa7025e016c13f85f102a208a424b8301068a01e404f802d001e0e4a018c03f008615ca007c4b103c10026373885900b600241f3803100d2003c238860708e614a4240873307e60ed455380cf092e072404c868902ea04c4217814107f203443dc816c801f0024097805b001d01a61f386e700b6120c2d3873301ee0dd446e81c90b220c7c1378431111e267c19080f90825003e1f383e107ca0f8c00783e315660f9c1f284d1096207840e0400f956208641bb8305001d00c6097805b01d1003e557833906de05c2004c00f001200c402d83750b220dfc306405d893e092a019c12f041100c60198ab3006208a4116800f08e61b9c02d802f07e2120439980608067003c23980310936002437382ad03b6216402d812f07e21ccc01e80330dce0fc407b8733090200bc03784450c0217f41a78ab1085e033406f81ed02e60ffc1fe831f01ea288c2084009801e11c42378b1d08d200c424d8229045a11cc373885900ba2acc00480cf00d218442e0842f02ca05e43dc809101a207a40b68723036101a6007803108d211bc02e822b045e) (ReplayFast.packedGroup 6 0x92013cd2d1a32316c66681051a4234d46fc81cd022215b41fa86670a8e0a6432d8ded1c02002c22a82dd01be2abc2b485911db21454553830900ae0ec40718027019211740a6815508c60c6c05f8e3b00b902465568aaf042e024432481f104710176755846d0c523aec073805c81db03b412240c7818e038c1b5400b8222002a076c2e910be07fa050c5dd05d2217c050405d9d562abc22f841b0c5615ec30b8eaf0916149c02e40a58c2e3b2c766848b0a6227f40218153014a067a06ac10f01a903ae1ad841481d3310c2478aa481c32abc2ee84b281bf0d6c36440db81d238ea06acecb057a130c069c28504b9017e768805e81a3023429e40cd9d6201da062c1950635030616a817a811701ec04540b980ea122c15f8ebc815308dc31340a5814a00ca050c1d709f9021601f826880ff3afc0cf8ed30109017e03a825a805f391c136846b005d017602180b880470a4408d4005800a2abc556802306d2017c0028aaf06d2017202fc07f05de07e2017c6290151008e5568005155e000c011802b093e0342011c0a1155a001455780030df21bd40dc85690b220ae406083e3004600bc009847306c5008e05081b9000a2abc02f85c907c6008c081820a818313345594023955e0cdc01140a1955a001455780030b56204c01586f90b56204c42b8005155e02842c88436813f09b4236845f035e027a045c043011502e6042819e816714542cc40218a2a0082054c50d013d02962bd83231d5e149a038ceaf00e1028617e83c48097019472686290096027e243862b0086185c045c19f1da20216191803280f706f42444077837a3b1203ac603091101c63018ec480cf394c73240659ca211d2025ce511cc90126224845a8017002c22b40478892115a021cf0305b50106781823480673c0c1264031894a2aba015c49f084100a609d81ac804703042e34021827e1b1a00fc26508d900361dd82d0800f001c13681c4801301240814005955a000c0048005156212a41c440099566204c1ca8286800b000c55680cd0b3a2aca001c0051026002400f8aad0006134449189210056140c5534003837200242c58159000a204c00f8857155a0ecc00481930bfa162c001800d0a9613441f3892312420ca401580c3154e012c051840f0042019c110402183ba12bc081400d801a0014556801f10ae002440985fd076612da00fcaad000a007c0118003007e15c40dc800d0012064c2fe858b00421bd401f85710372064c2c58813025e03dc17881fb0b1a11c41c581030116011c079402180420624238838b0342040a011c0090a062a9a00fc005003e003400480030086008c0c9858b09520a9a011c02907ce295c0dc81930bfa162c1a68389008203e422583d905de14841e8817f0f0208540848533014216d40f98657093607d423e81fd0a2e15bc011402981be0022011c1b9096a15dc242401f955e07dc001400d800a008c006801f1352002455684390f4a1e8c40986f5042a00a413e8692803f000c004836d154e028c1848023000a0034556801f0065008e27d800d0012000c13e821907ce01940068009000a2ab413e802313ae086449180db102600c437a849d01ae274c1f389a90372295c2fe800300e20f440bf8781056203fc1248a090ae214040fe8231022d019601f84710ae206e42fe80f901da0b3a018c0090a062a9a006c0090b162abc0dc8499086d002627d800500122abc558800d00ca01d413e821906522ab2004c00d10ae0014409800300ca01d425f836908720bf455880090bbe2ab4194837702c60214045844d06f2034c02a811c801b13ec13e8f031cd63b64001807b000a295c4098ab11352027c078807700e23aa46708d55028a33340d182b50aea062c07c836904da38cc15f8515001a3aec7238df90b5209942358629090e03ac7688ec30c0618ac7318e51013201bc3508c59061211fc018409f955a01ec0028ab11026167406b407b800607dc55740758dea2ab2038c5690372017c2c880f90082040c34083ed08fa11e42e885d701a9019637c80028067204c05c85930f120864491892101c100a62c581b9065213440ac401f80a201ea004c49f00020da42ef833103a60f8c05440058b3a2aca001caad154a2164373800315620014004881304aa0ca409784d10bfa042c09c400980062ac455984a9071100160018ab10b162a9442c81b9000a15c4004881304aa04bc0c485fd03260f2401081a10142042c08184ad0c6602ac27f81e10d6900260018ab3156212a41434005954a000c00f8f030052204c42c8255025e06e4558858b0696355462181cd199a04ec15a851519c2057c360833d031606240ae80091d522abc4c086e71c8e37e42d4803302b60012019caa718b2157c17081251a5a136c0df85fd01be070c00c8def0a8639ac18a84d31db203ba014c0031566007e55884a90711002600184c8800b11fc02b834d0b16133c1d7844f0a0a0d4404f817507ce1b52001caa50dce310c0e688591aaa391c6708ce90df600140008e3304da16745598f031026095419482b3037201d40978ed906ee08641828aaf1a5a0be41c2818b00062a9437382170d4e0d52001cde50bbe0da429682dd05de126425185a104ca0f1c235800300120eec1e0831280130ce42b382f704461c943034003955e000419c83690ace3794755826d1886)) (q (ReplayFast.packedGroup 6 0x2dc068862b039e00c471986bb1c9a15ec01c405f9cd6002c15f8aa5154e2ab436d855f18b2310c0e68021056a3334014850b03562aa428a802d036e16a4696808b053216441b486ed1bf202e47548aab0006346405f832b037e019431480311c660264068862b00ea0a1c021819f006601cc30b8ebb069a13b401a806b0206029402f4067804a0232018c0031a3202e45598e6b053209b428a836900160dc40dc85910dda15c41ad8df91c8e2a944bd890d06ca355403386230ad6179c143831b016e004c06c86cb01a2040c018862b00d63934276857b0111019e559890d0a361af46f2867f00fe355a02fcea91c6609b414c835b1bf202e47238de50a361aec726857b00e2017c03380a10d9619fc6aa40bd84da391c05b80d10c56073c35d80bc807301dc01c8eba818f2aac0018aa8817b39342bd807681133aec03bc6cf0916010c0cf803300e601dc044850e817309f427d8aa88167185c039408981123aaa032ce4704da0d6c02e40238102061c011827a806f00dc1ac806480172ac4212800a815b0da4223409f8b0a0efc1db408b8042033a041c481018d01e60e680b3155101de76986f280833b4402040739da21bca033ceaf0855010e76c804280cb0c64032405d8d9211aa01bc31908d900a6014833c80631a8c71e401580ba2aca008c1c7088d002e5598015155a022c0128aab154a1b9c14c8011154e183c2a08e331886073468c81110ada002c6f284550abe31640108d2107ea0b741328d2d00ce34d4195807900e639ac75e8ed90a3e38ec03e807701061b2c33f8d5480232ac41b4801105de0704554401195660054556891901160094008809f15562a9437384bb0062250c1c1403181162ac405e85710b1213841b48551058e00c2008c08b156200545558aad017a15c42c484e1154a1b9c55983691232206440d83550aa20b1c018830500220bbc0e08aa88023022c00a8aab155a2acc40c8919154a1b9c40d8355156215442c483690a7e0b14146801105e60c342ea85db0aa60d3432040318d860bcc04382c5058217e42f4817705b200c417385530a26190401b834901f9022e5588aa901162abc2c584990ace06e41b4855681172acc5558813002a2ac452b840d05de0da40e0405586ea1332027cd191552310c0e68ce10166348407480b8807b013c121402180422aa200acaa91562140c01e8aa515562a9c36c8aa915622acc18b83ef06ea12041a68595002a0edc1d680550bfa064c056403d84da391c7198c4315522aac00181cd19c202cc68c8d2101d2355405c82b5072e15d40c582f504ca11ac76c80251d7a34b414c80670cfe37bc01e80d11cd6137404540a995523384054408d95560232068ce4704da143205fcc43154a2a9c62c855f0555019e6708067155102e628a81ca815314541fb40a19c8e037204fcab301420f1a045c65500ef18ac04f81cf01523aa403b407f8bce063203bceaf00ee022c05c82bf00863af403f406b830e01aa057cab314e626a452a8909081502b62c8853309fe0402052c5fd01361144220843f090502865bf83a8813f18ac0e786cf01150276723826d0259024606186db02d102360018aa8811302a475440838836131a03ec26d08bd01ce136846c80d705dc0d940138026006c2718b050d49019e074846280bb206c48f83c680a73464696829908c619fa025c5fd09c50056009801509d100e624c85de804b0384012402f955e159c250402785aa02b408140259552164401c8ab3155e2ab455280250db6009c18b83750a9a3b641ad8c43039a34640888aab156215b40058d55031606dc2d48df9053234b42d88ccd0276348469a865b037e1b242a086ed0372391c4bd8e6b0a2a05f475d8eab014233840af831b0a860bfc025802f1c7a09ac33686ca804f38cc62181cd1a3204445578aa91562009401c8aa5029e15e42ee817d06720f7c013856d001635540c581b70b52099414c8d2d06d216443768e6b1d7637e47558ed900a638cc62181cd1a3204442b6800b1aaa062c0db85a904ca0a646968aab007200946fc8aa919c202cc6908d350cb6026402e4053999a04ec6908d350cb6026406a802e804f177419c8ab3155a1b6c2bc805307a624644cb83750c0e1254057802706f1017655785dd155a39ac75d8ab11d562a9476c83690b2201741b48ed9155e177419c8e3315662ab436d8e6b1d763aac0298919132e147c3038e3b0736027c06884e480bb00bc376826b09ca1d24335808d08a21564123404b9d5601943148aaf1c9a012c033862b0149014e55686db0c1d00e62ce8aa880630a041034027810e1b0a012c02515662aa4557849f050d0096553847f155e2aa45528c43155606e42c88369004e00e46f2817d0ace124c55686e71cd62ac41b88031154e0c2402b80e301920b1c6aa80970c8e0094093897b00a6177431080731262022201cc17d0ace06e42498aa5155a1b9c2c88369154e0c2402b898108fe093c071837f06f60e04064807d0a12025c323812707f21a3c476830f0b4d009e5568aa9037216445578567154e0c2402b8aa50122154419c85dd004e11fc2ee81b902fa16442b38369154e015c12780e301020b1c046825900e607c4076403184fa0c42013c06b155d0096557810d0ad205f4553830900ae38cc2ee802706e6020c04e80870072034c27581270062) (ReplayFast.packedGroup 6 0x3f2001caab155201fc5568df906b600a468c80b9008e000c6f2856d08aa1194719807905320694007801f000e3aec735802118b62a9c6218d550cb6146c35d807d0c56073c03b8107082a338428a801d0189001e0038de51556000e0018aad00ca002c012808d00ea2a9400a80e101061872003cd550052346405c85751cd6011c1198055000e37e428d835b08ca062c333805302ce02dc01b40079bf201e405c80070aea062c333805308c2146a003c00b004a000c00380e31c65001e14c8d2d000e337c0108503154d001e735862b000e16dc03c865b0a3600a468c802118b62a9c621835b0d76009c08384150cfe1afc0ca814d07d20042013c58906d215c46668003155a0194014800b004a02bc552807b006601cc0778071060a3aa419c849902fa19440d4819b03aa078c27784f3014a01642a8802680ab01e4072865a80a70d6c0128003001602dc03e86bb01c638ca008c36d0b12000c5568021154e002c01280ef002213b427b80350b5a040a008c369199a0094056801103c6077c04380de800f000c55680651cd60084553800b004a023403a80af154a014c03d803300e601c40668ea906d20d6c2c4820d1556075406486e7002a020c30e83cb09c20ce400384990ace0084553814d07d203041b34007800e0f3c11e82c700da025c09a81d8800f008462d80291a32310c003405380f2196c28d8e6b0042316c55380291a32310c02983cf079a13841ad81030d76053420b810680a7310c0af80790cb600a468c86bf0cfe036c075810680430094001800b00420c140338aac8043014c706802905e60094001800b01c600a468c80b9008e15b403c8299034a06dc6aa865b05ea38cc6fc8099003e082c5558055154a1b642b88e6b00422aa455680a900ca265c3038de50b0e0a1c28d81030d7601ac03e84ed019d014e078802900a602d416c806280a70094001800b01c600a41798d190172011c2b68079053206940db8d550cb60bd455481b91cd600847198ce11bf216441de83bf0102026413a806b003e0c2425a80e90a3a014c06d807d019d008600180f1155200a455285dd155a02a403286db132e181c1b482f701e60bcc2c883bd077e0204010827500d614ac05a84b481e706e455440f189f62aa203ac07503d501fe03a807e80bf01d402f406780ea019a077c07500cd00c603a803080ef01d403b405580ea015200ac075002902a603a80a881db01d40c6401980ea0062073c07505522aca06bc07501ad029603a80a481c701d430440e180ea192a06fc0750a462aca050c0750141019603a8064813b01d404e409180ea0242046c0750119037603a862e819301d41e3408b80ea0e9a041c075011501e60148d191886338403c8d2d0a0d007603a83690ae20fa40a68c6f0006019455283090b22015c064801d0b0e020c239823f155503562be8002806f00dc00f400f9bf2379400740d3804a07dc55740cf9d5218ac0d780439d762ac45578ea9057e010a00fce3304da007a063cd2d080501be1b4806e817f11c41c740b385ca05bc2fb4023877a0efc25a80228087121c0598032807b0da401e4033806601d402140218042063a029c00500a502f61f3833b124e13e203fc07f001500ce019819e8043008401440b98052346462181cd022102be00582bf004900ce0198074806300c4559405580aa2aca054c35f1565006600c8ab2814b0b2455940a18c2a2aca04ec81b156502464868ab2811b26a4559408b90322aca044c00109bd01fe00180af004901d613e8061155101be040860c80cf019c55940698b22129a032c919156501060328ab30082156c21140679232089a032c5cd07c6108a02fc3ab00bb1804009403d807a040a01cc2991a5a34642e981110ada00e2027c51d042500160028028808317740cc82ec80730414034403188e20ccc1dc830701e100960148024805b023c17585db04bd00160028aaa805300a42ce8aa880532ab455980031232002c15d82ef1352053a010caab000a2aa2001c00308fe0da455485bd004210f42c880d90dda2aac00083090d4a13c42fd843302061014257813d0bb60a52010c0c7004a391c1368df906b6310c666813b039a000c554847f06d235541c28465056a15d40c585bd052634b40638d190a0e196c0df805d155639ac05c8aad154a02442678ebb005237e462181cd199a04ec15a857500062aa423f83691aaa062c2de82931a5a031c68c85070cb606fc55580b915662ab4552809106b6002c04c80b71c66008428d402981a218ac0e78ce10152057c33f80310d7a38cc05e402192f6243406b85e71bc9000e0108aa9004a000c555402180160afc0148c43039a31645528aa70abe008415a835b1bf202e47238aa903721454555800300023464719857504da35541cb818b009e338423281bf00ca026407480d106361af435d8e4d013a073c0168e6b0af600e2016c029000237e47198c43039a31645528aa70abe008415a80031a3215d46aa818b0172013c04c80d106b60e5c23281bf00ca145467080e906361af435d809d039e391c726826d1d5201d4735857b00e201040cf8073006500a60338aa5154e2ab436d855f18b2310c0e68021056a3334014850b03562aa428a802d036e16a4696826d03720d6c6fc80b91c8e39ac02f8aab1aaa02340378d19037e019405f831b0d7a))) (q (q (ReplayFast.packedGroup 4 0x4200bc00306d217f40c980050096162c14184f1009a00b413b830b00b6183430980230baa1474065401580060d341cc808f0206132c2e7803508fa176c0d340118baa013a005c003000215f2003c00308e2001a004c0030022002c00484df097a05dc08180150bfa006200ac0030016001400480d306d215c40dc84bd01ce12ec02240098022002400a800900221bd455383090bfa0b0a00ac1810bfa0b0a004c003011e002c00a80c30dea00ec004401583020044005834d007a0a1404d855c8023000c00586f90dea00540c0801109e201a4081401180062ac400880d708e2023c228805d008100560018ab10022035c238808f0016137c25e8177020607d402e8040802300440018aaf000207da008c0030afa2aba005c0030036002c2c581930022005c00185fd08e2005200dcab10036005c5578567066a00740018017155e00040fb401d81aa159401580b107b9006e23880028017000c238800a802f000c06b808d00610056001809501560bbc076808b060a023c20e80b101260f62008c01b002e2abc19a802e80170f9c04883b8800f000c02b8309000e0da42c886450dda0b1c05d84f100dd001e003800300a21444053400780061b445558007061213e41b4859101461bb410281f4800f000c23f805700a2164400083470166) (ReplayFast.packedGroup 3 0x460688e33000a34646fc8099018e3552005c00b1cd618aa005c1cf00150036666800100d20044558808d0006001417282d903ea0b5c238808f007e15c41b4800d058e0114081802d04c60c1425780130292017c2fd8085017a051a004c471000602440038aa70012020c04e8089050e01841778537007e05dc02f8113059d0056050800e8017000c0348007154e0024041809d002a00040058011008500560fb84df0ae200fc0bb80430b16064c0258011020602441b4811301b201bc1d080be8023000c0c9858b00d2001c55386f5000a012c2fe813706d20d341cc8015050613c400b802d0616120404f85810232)) (q (ReplayFast.packedGroup 2 0x34640038c590ba604442b68aa7053234b4024800d007206dc005800f01ba0024001400f9c66003c71985a9002a007a007ce4704da16a4151400b801a002c001800f01ba0022007c00718b2041400280390022001c62c8105000a00e40028e33000e2a9c68c80a11bf23794007835b00fa1aec28d80c71aa9) (ReplayFast.packedGroup 0 0x5568aab1552000c0028aaf03ee00042be4005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000000400000404000000000000000080004a0a00004a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000000400000404000000000000000080004a0a00004a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000400000404000000000000000080004a0a00004a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 58, 77, 79, 85, 87, 90, 107, 174, 182, 206, 234, 250] 0x40004000000400000404000000000000000080004a0a00004a4200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
