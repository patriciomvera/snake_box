import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e4748b9)) (.fork (leaf 0x16626c49883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x1ca1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744a81d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x79072)) (.fork (leaf 0x1b22644a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5789f)) (.fork (leaf 0xba1542681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c470881)) (.fork (leaf 0x13e2644b893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd5da4246)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e31c61847)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc6d8623e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11018f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043c841) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdf5b724c)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba56d236)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc21742d84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728e3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x122894)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x640a813024043084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c48821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635469893)) (.fork (leaf 0xde19c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x124898)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc8589310)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe37a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742d81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb4561234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467851)) (.fork (leaf 0xd219c31847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239454869)) (.fork (leaf 0x14622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123896)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e324638c3)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10a169) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de33c5788f)) (.fork (leaf 0x340380600a113826048020) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe05b924c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045e8a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbd5732e4)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1962ac45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da39462865)) (.fork (leaf 0xee19c2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13a2644a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235464859)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e638c59873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a81d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (leaf 0x1da2f4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0xee19c31847) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd65a5348)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758730c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb355f2bc)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234467891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x20220430841) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x18620c21803)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2d857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbc5712e0)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4e899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x129822))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb155b2b4)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744a81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2022043f841) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd159b244)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e88c)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x134838))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb956b236)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd85a9248)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf37c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023f470881)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd4da2246)) (leaf 0x1762cc49833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba24c)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x72064)) (.fork (leaf 0x1422644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de344678cb)) (.fork (leaf 0xea1a432845) (leaf 0x130830))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1b432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e434859) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xced96242)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c631c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2102202402803004)) (.fork (leaf 0x1722844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x14227c4c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744680d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x20238460881)) (.fork (leaf 0x1ae2644b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0xd219c23827) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758723e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x14227c4e89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd259d338)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c821) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d439835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdf5b736c)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x5702e)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbbd702de)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63d479873)) (.fork (leaf 0x19623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc33857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb0d5a2b2)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a88d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4688b1)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd7da8248)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x17626c4581b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x109159) (leaf 0xe35bf24e)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb4d62234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x15222414809)) (.fork (leaf 0x1762744d81b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101a1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe05b9370)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x202304588a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1121cb)) (.fork (leaf 0xda1a432845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x112a23)) (.fork (leaf 0x16625449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc6d8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1d432845) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122814)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc0d7a2f2)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e634c59873)) (.fork (leaf 0x10f18d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce18c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x124818)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc7d8830e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee35c63857)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11a804)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234467851)) (.fork (leaf 0xee1a433863) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239464869)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123816)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1111c5)) (.fork (leaf 0xe619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4581300)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfa1742d855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x110a1f)) (.fork (leaf 0x1aa25449815) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb1d5c2b6)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x390360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744a81d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a472869)) (.fork (leaf 0x2022043e841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdedb624c)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb9d6c236)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1942a845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd8daa248)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e470881)) (.fork (leaf 0x10f195) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc658523e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3646b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10c145) (leaf 0x1be35c4f897)) (.fork (leaf 0x1662ac51883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7506a)) (.fork (leaf 0x1722644a889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844f899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15a2744688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2844e895) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcdd94242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd651c833715660cca19bc337147105de0bb86f514790da651e848b0926024425d818e86cf28cc0c4851703c90d9628b85190ea10d760c484aa86a70f241e2818e83d307a4519434d88ae15121a4c69914590d1e234832f8ade14e218cc8f106310cae1bc837b02f10c760a988cf063323d40c843118d3a28b2184caa50f450c1e4f689e50a810c162b88538860714e4180c37506e605e217fca3504d62a4c13342fd911628e20a9ca3b1196054c46742fb84b20be61b1835f02f10bde1b4836702f10b9619e8343031d0b8e76b8ee6841f083c69842e1841e34ba16fc20f1a590b761078d2a85b7083c69441c5838a3112164c1c518850b1e0e28c40858b071461f42c1838a30f20c6c18d186d0afe0c68c34857b063461942bb831a30c215cc18d185d07560ea8c18856f075460b42b383aa3052158c1d518250abe0ea8c10855b08bc5d842ab845e2eba14cc22f17590a5e1178baa852b03f45c74225844a2dfa147c22516f9089e1138b70847b089c5b741d996c208f40ec8b52851b08f45a7406194520182142c2db10a628f2140c9e50c2e1e8a13eca2f016a110408f425b914e22bc21b83fa84b310341fe425794661d6c56c875884930dbc0bc424794721454122c2f30661090e3af86ed0e7d08d636286c7149908a60918a2e841f34940008d2683cb079451941e1945e047c01a812480830c7c020832683bb28c439f8ad30e79075e5c38b89014718640518a3a817318cc05c8a3483ab30340cb8c0e831b30ac616818b83161bf40c68a348317062c51941d398362a2c60e41c59872066c61d41038cb628da080cbe102022f8a005c00b17e62f845f1810f0016077c1178bf302062e845d88bc300162fd45ec8bca821f2ed45418bb682072f8c5f08b9714ee2e62005c243020608bc5d981df174a08a45ca8225170a043c0e981d503ae07740e2800b1dca3b8c58a400b80162c8a0e2c1c5166107760f08b3a83af07745a441d583ae2d620e9c1d316d1043e1078b76820708bc0ef80fd044a089c5e38bc9176a2edc5d88ba117462e5c5cc8b9116fe2dc408781d903aa2d445a98b4d1682040c59f410f96c22d6c5ae810f0469090e5ee8bca847b08f459e8193167d08f60ea8b40846b1a94517422f974e06645d441df81fa08a45c940fd845e08d40ef81d903aa2d8c5b28b5d16a22d4c5a68b4101fa2cfa11ac22716e508be1128b80845308a4113820f16e908a61128b82844f2dac0018b6c844b2de40ca8b7a841f074c0ef8b6683a7075c0e98b5683af07740eb8b4683bb07840ee8b3883c307841078ee31dc22c4a107c00b164107860e28b2e83bf074c0ec8b5483a7075c0e98b4483af07740eb8b3683bb07740ef8ee11dbe2c420efc00b163d07760e28b2c83b3074c0ea8b4283a7075c0e98b3483af075c0ec8edf1dba2c3a0ecc00b1639075e0e28b2a83ab074c59981d503ae3b6c76c8b0a83af002c58c41d5838a2c9a0e9c1d303aa3b7476d8b0c83ab002c58d41d3965207165148b248017289458b400980122b4400541c180122b3c00541a180122b34005419f80122b2c005419d80122b0c005400780122aa40054005800a2974003419b800a296c0034199800a29640034003800a295c00340018002295400141978002294c00141958002294400141938002293c00141919456289c524418f94522894523417b944e28ac5224179944a28a45214169942e002a0b2ca110015058e501800a82bf2804005415d93fa002a0adc9ab001505664d4800a82af21c4003415590d6001a0a9c869000d05464318006829f2104001414d906e002a0a5c70b000d05263848006828f1c1c00341458e0a001a0a1c701000d04d637f80068267191c00341318c8a001a097c641000d04b631f8006825718f4003411d8c6e001a08dc5f5000d044e2f88006821b17bc003410b8bda001a084c5e9000d041e2f28006820716c400140fd8b5e000a07dc0070b5a001207cc0070b56001207bc0070b52001207ac0070b4e0012079c0070b4a0012078c0070b460012077c0030b420002076c0030b3e0002075c0030b3a0002074c0030b360002073c0030b320002072c0030b2e0002071c0090b2a002a06ec0090b26002a06dc0090b1e002a06cc0090b1a002a06bc52900110356227800881a7113400440d188960022066c3090009032e183800481930c1400240c786060012062c3010009030e17f800481830bf400240bf85f6001205ec2f9000902ee17b800481430b04000409f857e000204ec2bd0001026615d8000812f0adc0004093833e0012048c19b000902360cb800481130654002408783260012042c18f0009020e0af80008103056c000407f82b2000203ec0cd000901e6065800480ef03240024075818e0012039c0c3000901c6060800480df02fc002406d817a0012035c087000101a6042800080cf0204000406580f2001202fc0770009012603a8004808301cc002403f80e2001201dc06f000900e60358004806b01a4002403380ce0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f3466745f39bce23dc6f445f183c2063a2f7c31f01860c822f6c773042a0644002818e8bd7342c1178d088bd3336c66e8ccd199e33045538cb88bcf240452645e58f7e28d22f1c8270fdd178633287ee8bbf062425945dd865615122edca350af202b413045c980b2176c51745c7947e11b42e2c51709bd16f651d835314760d5c206839883db07b451945bb845e208c4128a33145e148c02b81e48b73061c0c28a35104628ca2b3ca3908760dd21f3ca3d05ae157424543e391e623bc52643c391422294197c32f14810cd651e82d30976123a155c57904c10aa651a826f04d10a5628f81a709d508be51b822f055220ac519422f905e28ba0efc6310d4d07561f38a4083a70f8c47b8a3a838b0cd451c418d947a117427a848a82ef148c2b34175832616ea094c17502ee28c2080ca2f045229d409440fd878e0f0c525400b83a616e40e2818d044a30a40ea82ab052a002c07e81df045e30245fb8c0b176a2f2c0808bb717f22e243378a2c82032e3c5d18101176e2ed45fc8bf7172e2e6407f86a1145d04065d88b9f175e2f145ec810117dd0a5614a8bbf17962f52155cbcb05562f645f8800b181516e60d78c5283a7319c63285b918aa074c62b45b9844a309415f82c9056f06bc6284225856e16e414c8bf1044a0aac5ed45b9980e0a645f58be117c630145fc8a8717ed0a661128bd51795089e0ec8bba844b076414a8bc083b30a642dc85bd044a089c2db81d88b7b075c5c645b98b562e722dbc5b90b6e28bc5ad85db16b916e651c85b90b6e28bc5ae85d916b516e65198b5d00ba2d6a2dbcb5b00b22d722dacd17000e34622a9cd51000a354a2a7c54f145e38742228e1a8a9f386c1f48e1c8a1314242a78a3d1cf6267c73e4509946239ec2848e7c8a9f39ec2538e7c875b0eb475385531d490eb651e83ad1d4e153c75243ad875a29022d9cec703823b22156cecf00123b42155c295178a0ab42d581df17410a5615585b303ae0a522d9c5ab173d075e0eb8a2c835f311c0d78c47146e1c5c62441af946231240d78a3e85eb351417a8d4284c3098451a45b1947a11541b445af82fe07cc0f645ad946607dc02581e8851333341448cce8b572e5c05b8b988b532fdc5fc86d30d9e06422d3cd8f1b4636946ca8d971b122adc6bf45a58b7e1a522d1c1910332063a2d0c85111a5167e2e087408b3b000416682c2889f28b420b840d089e0d222cdc8ad0c16180a2ccc6a30691165e3098195115a18841e844c59cc21314731459594661d5409a811b0321164651d8591160623422c9ca3d13062bf44c24591919228ea09aca33091a04d43aa458f86aa0d3c0c7458d946620c437d848c8b1328d42bc85830b0b28d404380ad031d160e51a818109a516066f38de90796242451d45779482272458189d084930dac124426b84d628d22b9ca3f0a2a13a22a7c54f0ad7154c51e437594720b940c7804d06e902fe1da80bf0775159e17984aa8acb1cec51845638e2e28da2a9c9e30aa629022afca2f0d5604742a5c6b70321150e10c821b02f114fe1938041147a124c24580cb0122063a29ec80f052628c229bc9df147914d605e818e8a6713bc27d8a4a8a5f292c14e826f04cd14ae51f84ff03561382294c69b1459094e53882528a4328c40d3851d946205b40f981ce8a2309c40b682548a1f061c130405b8436022a02cc05b00b228ca27cca3d09ee117c24544f3897612f40c744f188ee11d40bc44ed94720cd419c8a6907d228ba26ec9df09ad136e51d88cf15fa234208eca2f0d56047435344d985ca0c8226bc8cb147513564bf8a3c89a709c4134408784c2099c04384d184e6063a263c80b1459130e18c83b7098324144858190895f1dbc52644a789f228fa246c7511465121e51e84bd02de123a02dc05b0bba28e2242c2eb07a60eda1d5c5710755120e36a86d714991206305869488ff1ddc3bd8a4c86ef22f41bb447d946e1c4c3cc87f088af28dc4058456875b3a9475383ad13ce28ea221c515088511ee51b88250f221fd223cc51509c9118e40587f088b723ec47c819088af28dc387864d104e0e8a229c55d0721114654781ea889f184c51d4333866628e2226cc831931112e6668277199d111e4a6892a88870bcc19d443f95ae1ac2093c127145d10c651b870f0ff110be51f84690857145420a442791a628ea212ca3f08d2108628b8414873b27c41ce441f946607bc54881e8883b1c4c20dc6e90dc5106651f84df158a138a20ac4df147d067e747819f1d210f2e6f383cb1bd110460948a2e824728bc53981228817273457d89d281730ffc55d83fa816f02dc05c8a2e87ef36e46e743f59c4e067471443eb9d620faa1f9c36d07f50fc655e854087df1f1c51a43ed946e196450687f48343068475d43eb83423ae21f4c955088628e21f3c543154214e21efca310e76051439c43d592aa175c1d043d18c96180a1e7c551043a14fa1e6c7610eca29321d8ce61097e398a1d6cea50abe3a9a1d5c21d0a89068675a81a11d6d0e861d08a2e873f28bc2eb839e87531e6c3cc817a870b22e41c243a38fe62bec3fc43a18d4e2b8c354439f945e209c32686a6873b27d4526439b8f2e1e540bd438d957e0ff21c3c0b514690e1645b817a83df07bc519438193de27cc526437f891e2abc248431d863a28ea1bcc4b1156a12ca1bbc8bb02f5) (ReplayFast.packedGroup 6 0x1e6420e40638892018a0ecc1d917ce08f42d98bfe855f0764157850917d1067e0cf83ac8e0f067c38345b78b6e1c1a3a8ce5f1cdd1d3e72e8e6e8e8f397c73647459cba39b23a0ce3d1c9d1cfe71e8e4c8e7b382c170473b9bca37ea39ccde31bf51cde6f28df88e6b378c6fc47339b723742398cdbb1b9d1cbe6c88da68e5b364c6d3472b9b2636a2394c2c71af5083e67a820e8e4f33dc10747259996337a390cccb19c11c5e6508cb28017002c648470b8016323a0ecc70b03b22ef2385cbb917a50ab675f82ac85933af415642bf9d7e3b0a15bcebd1d85043e0878c78851b043c63b400b821e002c63d4225851a317a087c70b056e0b2415f810f044a309a385c28d18c51c261468c60855b3b0415641a19d6606821d6cea307591c1e75083ac8c033a7c30047059d3a18020cfce79033d16de73b819e8b5739d42db454f9ce616aa170ce1905c10b7e70b82de87eb38541fa854f1c410fd61fa8e2c8e0737ac380cdd50dff370437ecdaf0deb3664378cd830bd70bd46b642c79a820b1a162cd3f05890af669e82bc8aa734e415d42f585b617ac2a98d3705ea351a2a9c5531aa917ae6af8d60841f341c10742b19a0a0ac214bcd03052d16d667f828e85b71bac16d85b519fa17ac68645b58b6a346a375cce70dc73344370ccbb0dbf329436ecc970c0f3204160cc6d057306bc62c42af97fa08f20d7c5b3035e0b0415c8c1f17f60aba0d7c1af189516ce5f2850997722f3a0ebcb4d03ad0b8e5a581d6855b0b8c15685b31d990ab61568ed485c70b8c28485b31d9514261568ed2833f067c74685091d05067e0cf8e968b6f16dc74585091d0116de0cf8e948b5716ac74485091cfd16ae0cf8e9285c30b842a78e2485c30fd471842df85be153c71142df87ea38ba16ec2dd0a9e387a16ec3f51c550b1e16382dd05ea353a16ec5531ab90b1e6af8d68858b0b1416382f51a990b1e2a98d5a858b357c6b342bd857a0b1417a8d4a858b154c6ac42bd9abe359215dc2bb057a0bd46a442bd8aa6355a15dcd5f1ac5083e10782bb0bd6345215dc5b51a450ac617082b10bd6344a158c5b51a410a5e16f82970bd6344214bc5b51a3d0a3e16e828f0bd6343a147c5b51a390a3614682c7021e308c15e428d835e313a11ec23d058a0aec1588c20847b06bc62641d7852e16ac0eb828f047a0a342db45c38b8628b229ace850a323a1a222ce11082e383a1f4c3e9088a28ba161c001064e010429a82c2895f23cc47784af0631021e0438a34860729042b6830280b70654057805a82c3065c0d8818302c1179e6f38de90b02179a301c1950c0e180a2d0ca3b11fa168234bc371086e0fea2f0ca37104e17822cfca310ec6167a2cdca37141a1782288c1950b35094e138816d04a614422c5c2cb14760a1416685371199106e0cb841a89a728d40be84d2890328b432884808b0f06541e8435d93ee27e41ae8a3487ab0f545174243848628c228dca4113c2257c4e54347868e290226fcbf917ee1af4516443989be28fa1dec3bb156a0ef2004c51b001210e42c54311877e29d41dc41cd945a1a5c56d83108383104c0e084fb0b0d068e0cd84bd02fe07cc0b781a2839728c40e58a890399150641980091346254c50d41278a822902091c123024d0dfe1bf8a3c87470e8c51b40cf8332033a36dc75514651b663ad8a328a7314e452046d78f8a28d236ac7c314691b363ab8a328d971d6451946c98e8228c21c8c39114751b1e00088488d8b260451e46c3910a28e2358c1c10b0d1a5634a8a2c8d5f1a5c51646ad8fea28da355c7f1146d19260cc86488d53233451d46a780020b0a352c8cf147517de00185f68d4706744ae46a1911a28e234fc8891471122e2458a3c8d3b065c0b0438f871e28ea1c9c39314750e561ca8a3a87330e6451d4397872e28ea045c19501151a6e0c9802e83d707ac519430b800a0c2a249c493147912262448a3c891f123c51e4491892228f234cc19b0345079e0f38a3283a307445184693839628c203dc00300f5071e0e38a30839f073c51844e789ce28fa270c4e1147d13962728a3e89c7138c51f42b5832e1b8a132c2651469099e1338a3484c7098c51a4007800e0ad2134c26914691a462748a3e8d1f261451e468d8e6e28c2344c73f14611a1e39c8a308d07261c51e46818382284a19cc33914710cc61988a388cfb2734520467b93a2290233bc9c9148119b63fb8a368cd725f451e466393a62902325c9cf1481191e4e58a4082430484517411f823e28ba29dc53b148119163568a2e8c87065430146418d6228ba31fc6a7145d18f63578a2e8c771aa451746398ff228da2ffc6ab145d0ace3f98a3685331fbc51b42278012162a087c2b3145a043c6008bcb17ee2fe460186bd17c62f9c5e88227176a040c5db410f8bfe0a645f18be117962f44087822688b7379c22d8de88c6f28dc3f88af30fe918d651b880b08f907260e48a3082ef15e40c481768c67038406f81788c5328cc0d8818303c9187e50683fa8c3b28bc1508051023d186e63e876718fd18662308178824b0494517461591fe241c526405f80be063a307c4e7147d16de2db8b5e85330a645f543ad875a3aaa300c3ad1d5117fe14c8bec83af075c5c545ab8b562e6a2fec1ab035a09222fdc03d00ca0c822fcca35016a0a8413043459b2a0d146cb45f5999a))) (q (q (ReplayFast.packedGroup 6 0x178c51b4959831209a24a8c44b19b51f7e51780f50b96157a2cfca310b3e17043b189508fb71f7c3ed819092af22ac456817a92ab145c0c281e492a728c4364895195d615924a4c1e7153207ba1aacd9506aa365a4a0ca3f0a3e06cc20a48e9926623a249fcccd050e333a49eca410f2227dc33b4835906a15e449ac791146924c65fc86bd17ed222651d8dbf07962222496ca350af2062413147ef946e1e4451b847b104a2bc43f749298f121c2c0bd49279cd6394472a4925946216fc40a86869247398406a8e629243075c29a82b9089a0b0430d8c6a8683138456384e2867f0cfc1a08a4a923f21dc4a3892a923b28fc27f81a709c9246e51b82b30cda19841d4491994720d146d14917868a367a486c1a10e0a0fac487438d871a0ffa385ca3d13be213c26a400b8a6a1c2c48b8c69122a24340054917851a002a48ac1fb18a9244e51f8e3308de38d229acc1b02523072171c535147d075e48981d70b860b8a489ca3105c6010c0eb4911884628b2487cec505592436112810e9213186c62b40d59332265c0c840d181aa03441dd490785d60f1418848ff80a20154517894d147123f61798433077d23ee4fb857b077d23e635c86bb149923b651786b50c4a1902142ca3b050a23a630b84d691cf2b6c21348e5945e06442e6855e91b728bc35a86250c8923663158586894f129c51e48d7859e234e17786a68847108c49e8a3a91a300dc34d43a1945e18c41d046c189e60de235fc6c10d7e2932467c4f709c11b66519875f0df21b62466c4ab09660bac049818e919728cc3af86f904ad21666da8dcd1bbe2162464c18b04ad23162b78544915f1d7c0c848a5876239a2448cc7d041231fa447c17f097a0de2446cccd0fa2333a445c61b18d61b72444cdc7110f376c6f841d997960762442cd9f1ae636223bacc7d0eea31fa440c815050121fe73089991cc507ee63e81fb18fd21f66f383d91bd112be25786a3149921ee51780b5023d21e615b82c890e731f43b98c7e90e3328c65543ef946628d437c86cb028e0fba36bca33146a1be436b81470d9521be2a68544898333343e98cce8267379c2608de8825b04cc09686a490db05cc24846d58daa050c2f2412f884e04bc26b45278a4e28ca17eca390d3e2bfc17e486b98fa1db463f48698096079a425ce5107621d1472c8e6910a512e625c884a90b31cec3bd873d1c0e1cfc16f885890cf175c5174865856a05ea431c563146116566ef8df4821303d407881090b29218669982d91a69217628a869082171a1c085868890b31d1471d885310af392442ace591cd1074e0e9818e90a716dc2d581a10e0a0adc1f582c8909712dc52547cb8f960642424c619147d211e517894f145e18c42eb863e908b182432148438c822b7c2ff4841945e1ad43138644907f154429d483d8c5a190a419ca2d0c2e205434a456b901620ca2b0c5610ad517e651a8579031217e241dc899112e2932308ca2d0d6a18441a4425f947a13fc51886f3133e1a3a12ec25d04be0792227ca2d0d6a113a41cc5390ae228d216cc28505b228ea41bc265151e099a41ac56d0af619da419c70f0ff505760ae8a4c905f28ec16a83c5073120ae51885ef0f521a4a409c1a70841203e23787fc901b1c7414c4599945a182c2cc858690130a6457886ac8a7b14f43564807946a09c40be84508fff1c6c38c817a8ffb186451987f98e3a13823fbc1ab02f11fd605b80b50c7d1fce42688590d8d0546361869f02a21652212c42514651fc638a871302f51fa611780b70c7d1f9651a8273015a09923d0c6330f411f8e389841a8fc328b430986b506911f663328a2d1266184c35a880b06910556347815509a918860d38a311006158c31c420389ea18620fec1fd04060d4a301c6210c051f560d38a310ac6118a3e7c46f08aa11a451e89e10c8d028e0518a2c8f8f08bc3564091947628f416b848b092602442de47c5946207dc01e81ca88a328d41348a7904d507a6519845103d118662708a990d21117e22f86188f870a6c1518a4a8f8320743ff83a28f7f0b2c35347bb85e21a9a1e7c3cf14811e7e01b879e8f7306a414c418383061a723d9c47308e205e23d8c1c7152a07223d4c1f303ee063a3d0c437080d1e7e16b8505063d1e76149847a8f171974321478992be25840bd477f90be1b1a3bdcdf51bee0f2c6ed87779b7a371a3b2ca370e3619a414c476189ea28fc22a85728ebb390c72b475b9c86394a16ece371c260b723accded1bfd1d5e17a8ddc8eab370c6ee47539b86375a381cd9b1b611c061478d848dff35bc6c245b59ade362a2a9c5b50aa51bf66698ce88deb334c67746f18a1232f2375cca719791b8e6538cc285830b0464c41af835e31d2370cc5b18e91b7e0d78c6e8dbb316c63746078bda1c0c70045ed8bd61c046f745eb85ea1bfc6ec42f585ea1bf46e242f585b61bd46d942db85761bc46ce42bb851e17ac6c3428f85ea0a3c15d82db1a750bd617a8d70851f16cc14786eb1a0116ce2d186e319d5168e29786e119a914be28486df197d142628486dd195114261608607193511265508549146a151c29742c185720b0464242b9835e0ae463841af855e06bc62e402f8326014c017435586aa224c44d834f0b4510763b6820d0bd90f4651b871b104e19843f743ad917218240ca878b0c5a0f4211ec19712c2) (ReplayFast.packedGroup 6 0x10342024529945a184c35a8528874328bc4a783a0840f229c35741ff83fe081c1a94725999a0a0c667472194760e5c53883988d5f277c2f844d58e4a1c846668ccf198a32e45538cb682d328f44f084d482571abc095869482bb05a40ae46198ac2277c09340178022005c12482ed08660ed22f8ca410c8e2be43314151947e18642b986910a32054221eca2f049210dc05f85f085c30b8421e42bd85c21cfa14bc29705790a361468c8a8e83043c646443d887a1d024acc43d1c95181e1fa8ded1c090b1e16e886103ae14d430342c5858a21841638d7c90330b146bc476f858a35da1fac3f512c50b7e70482de8a4f0f2c51d81330ee21dbc2f345258a4a28e44d2852685270a4c5188819145924a64948a3c91af0d7c46b407f83b601fa4aac4ff130d252652087850a35216651b882710b115f64fb8a350afa25623efc0f30fbd22d651f89a508aa1a4241cc433080520760d889548bff193440e86b90bfd109638785630849204e4098a3e84bf13d412f47fd8ffa28fa3c3c78514821e1c3be88388c1b1e0c306878a8f831f0451b4203840628fa274c51909d1177e2b785de8f7f11ac3df4215916a0852265c8930b1e226c4c144c59cc2398c26284ca90132524519459d88b20dac178859c8197202451b40bd817a032c25646e78f021b9c38982b48ec31d8451f46e18e121b821acc3590781298651780a90249297e4fb864a94bb11ac236817894b71e14323439b88da0e6a52cc6a702f10e6e237846b08aa11a40bc8a3d1482064c4ef839b0cf9295e4ef8a4094ab092c0b98a3094a71964528c8230f2215aa527c46b11a5292670382de891b175c24644678ec61b32232c46508ce05e2081c10314591cf639e873e948f35ac6b945d985720b0422681fb18d1017602e85d914651046517812514d21042522cdf11487258c70183f4945728dc010801905661aac1178af7010e02a451a4a299016288a41bc021003228d425980a9106d263e4c78e6288ff31f423f8c7e827704ec35e8a2e944f20dc51a4a25945a0d245698528915f1d8c457478d8f1e1e340bd4149829206424f4cbf917ee04ec5168931145d243e71f8e451cb61d442db81a1121e0fac3828927924e16aa340c9e90d01288e1598af70d5528866ca8ab71b2d1d663ac82dc943f28dc38788230cd9286e51f84ff1435287651b82b30d5608bc57b82669437139448e871d14651a7e51c894d0bae1a7a50cca2f129a18fa50bc94d126624aa0e7ca3103a229940e74a15881a28ea509ca3705322b943364a118d9e28b2064c0c9031d283e51a8cb70bea330466b49198a2e12c455a89da90af10f442b48e98b4e24622d7c5af146513464748a3a896709c426844ab86c215442a240c1895603042594a03947a1bbc26a48b194661d7c37c86ca824f29042b7821d024d199e45888b502f516c651b8a0d02f60ea43338298836f28f42ae82d50b6101fe03f802b036d17a666e85e9196e3302199ca39038a2ac41994a01892e12641da49ff88d61eea388c5d50e2205d62df817493fb223426081908997132c525450f946a15e428747db999a1f6c667432186462aac19049fb8162022a4fcc43d1c9127b6555839493cf184c0c849e38a2e12aa4edc517096519a651b866901c9273e305884f02f5118e51b87f108c506760ce8a4c81cb03a407289cf146d1b163628a3c93a7201430b869493a30354001818e8ecb1d9451b49cf90061fc435546c58d8a2bac34149cd80060f4c0c74185830a12aa4e5ca3b109e277c213453f947a0b5c29f49c9946a09a45398264937328cc0f58a6703d926d62b184e4936308bc41189b1146926ce51b822f054224d440449b1816a09823b2c8230ec905be0b784bd092926be04d8394907b08a4036811e8cbf35fc6d08d6b0dfd085632f883c841b31f463f820d042a063a4d6c441135702d41da454b8d6a152a4d4c2d709ea0c7a349c1c9011a1a4a4d3c2d1064d268e2eb85fe8f7f0d6417887be933303340c74987946213d451e86f3133e1a1a2e4c99f09c5017602e85c9147101ce03b807304950e3e51d838f15720e424c2ca3302fe07cc0f54983833606424c0ca2d020618e232dc6390cb628b2489ca3b13ca0a12473ca3b11ce1aa2429ca370cb2283431b42e385c6396c3a8892710a521663268638888b0b8c22289131b4a36dc6cf885890970b8c425497f85c6214a39ec4450e790b76489844505b9153e171854e87eb11141fa47098a6a1c222a9c8610aa50a3e29a886103ae0a3c6c542bd90c20af22d1c53503ae168c67742c590c20b12394c8610e510a3629a828c844b14d411241af83ae14d40d7410f8a6a043a17ac1d710c214d417a8dd6857714d443081d705751c060eb853510c21c02378c53503ae1bc2297c53503ae14ba2f5c1d710c214d42f542db83ae14d443082db1b611b7e0eb85350dbd16ce29a81d70b6525f60eb85350b4633a2160c53503ae0b0215cc53503ae0ae2157c53503ae0aba0ecc53503ae0762284c53503ae1424661471780161c5a3abc53510c2075c3ab45b785c616da0cfc2e3033d1c1e17187068b570b8c2d5474192261d0239fc9130e7d0b7e22282de85c3111470682e092c7244c71c443d922638ea152c6510caa05ea113c5750a2610f415282268d3b061c34e495d82f2092417883b492b7072401f81ce8bc7)) (q (ReplayFast.packedGroup 6 0x6423fdc75903ae1d061e58dbc8e6306841f588788e0b1c141f540d381a61cfc19340d381ae1cfc52580d3080917b62b089df0915018602c80608bb32c34583453595061fec39842e38ff62564171884b15150fd65868afd0bb10b765418b0d15fa0fd2163ca8315fa2c3416341d795062bf4586874105ba21840eb85350bda37fa487c7fb121d111654187fb088924865868afd12412d0e3fd884a92ff1fec4bf470395061c0a147cb0d15fa1d0414745a395fa2c342d1473395061cca1fbca8307ed06be57e81ae85eb2a0c57e8b0d0e820bd2380cafd161a1c02378cafd161a1bc2297cafd161a14ba2f5ca83161a2bf43a085ea8dbf2bf436f45b395fa2c342d9497d95fa2c344be42c195fa2c3416042b995fa0ae20eccafd03b11136586844c8a132c3457e85088e2f2c3438b400b961a002c6508cb48eaf2a0c5868afd0e821d5a0d0c7fb03410fae3fd83ea96832a0c6da4b3f961a327a59ecb0d19392cee5418db696731cfc5258429080910fe21f8644808b011434d4b37945e10ec1fd4a8187fa2a0420247cb8f921f2a59ac1790c6600dc0174b3381520482598c037157929860b9854d091504de14e813714c12cbe31983fa965b10dc1f942db945e19344a7884111c90aee5868a8315fa0aec3818b1b05b524363fd870712192cae2258cb68fd32a940cc80d48b0728d40c08a3504e2160c3f48264965316e44d84b27948207541108300964b336465186ea964715e44f1427f84fe292a37ac6f5052d2c8652089e114b52c7e517894d134500d601a8049083d2c7651a818908a12a9e0b98aa6926b15b42bc893514812c6e6bf8a211b011fee756857b1d5d07fe66385e883fb07f40ff80fc8f9b1ffc41387fa850f02dc055864084f71f3413d8a3485070a1c141818e962b28ec44e89330d492c36649821f1929254651f84ff10911e4e51a8cb9198a254210fca370f26087c51a4a8d946e0acc5868b148927124c546848e963301240c74b178ae21e0a58ac827145d136601e84d8962710dc5174b1193f23962587c87510ee05ea586c9b105651fde0d687f696171bfc388c6fd0aa5010e2e180431461143619f8a4b0a1a0ce232bc65710ee1c42583cafd0c3628c410689e90bb109e66668279199d2c0e22e854d10d92bc628084e28d8f1964578466782f6199c3634a1586e222cc4508a15080505ae0b5816096032bf45178be112620ae257fc4b304d50abe57e82af14592bf65da8103176d2be66568cc115392bde3b78d8c90db28f427b886c879f15c41ad83ce95eb05e405983b48f0711741b6886e8f031e043c1817a855f0abc0ec893117c52bc640582b295df13fc27149cf9476239c4e784da95d700dc51885c312a506163d982f303092b8e0d881b306552b860d681ab06552b3e51e82d3066a2a34249473f88121cfa4c1c0ab159d24161e9890513050da651e818f05aa0da24d5c579135526b6179857913592b761e480ab07792b6651b88050c6d2b5651b87850c6d163e6ca858f1b2d2b4e05a8ab895a30a5c66b8cec899736542658d96959f0f641de4ab9876a2ae41db4acd806e05e2565c8891485241e1a98907077602ac0c74399872201d41cc4ac59476185c56243f58e820fd429a886103ae17b470242978e820a5a163c741058d154e3a0855285631d0415847278e821c9a107c741041d0aee3a082ba8e031d0438042db8e820b6a564ca2f086e0d5c05a83bd03c20d4a562ca3b13ca135a50bc12f0321193e3278a16958715e451a49839306063a560c4f509d52af607080510d352aee0aa814b03212ade51f8455156b13dc2724ab380ce01ac1304ab1877e01c41da4aaf8ada15ec33d4aad881a0d5c20348e994822794450867c90af147c20c47319ae6363c248872b1b6e1cc46e587351bbe1cf46fa87451492215c4bf44919b1e23a20b8ca3d02e212f42484aab9bea1dec2f98dd290e3336c2f485f510e12aa65208791141227d43254aa78aba0932552c4cd099e063a237c46f147d119e51985cf08cd2a8e28084f50b252a8651a83ef15c21b5a3bccc7d0ef231fa09aca330bae209c09a489b9b2a226c6cb4a9d8896335a545ce3f1c89274651f870f15161ff233ac4cf13a1052608581490d1119ce33a867312a5211e4238831145d2a662a486b0885f28fc3308a97085d2a562e787630db5258e4b18a3a952300140c849d1899a27424f3c62d0c7d258e4f3831c91e328dc3c8883e8e1b28ec47889628df7039c075870d0dd21bec53f4a8b89fe28c203bc07704cd106e4b0841a93c706244f14a6984ea09bc52547e1946a09c40c089c8838b28e419c8a69038914a6516852915a61f82543c0b5086e0ed23a0ccfb052633e2087c741021e2a14639410f821e322a542cc7d18fe31ac54e8c68950736b41b88daa94ff1e244324a7d8226064253dc56113be0e5242ec64d145d14b62b0852d0cf51a7610c846d0d3920fe51b88230e3a0a621cbc0cd018e0e5a17bca4105ee20fa330c46910b9197632e866102f50cc651c805708760cc253bc1f903ea292a53ac60b0c8529ce1f48947080929c6517843703c129be20682d70081079e01a804903cd29b66fa8a4913f1299e1ab84330d5d298e20b86a4934b19343fd49879be237cc2f98dd30ea50176518875f0dde1a2202cc05d00b228ba4b1c85111cd1cfe2098a4a8d5f) (ReplayFast.packedGroup 6 0x16d21a5c275069625e21d0ca2f0bae20c41d04b3b9b122cfc5c48ddf173129667238e551cd616ac0cf81a1055a1d6e5bb854f1cca399c1d88e3f0eb5243e6518cab0dc62e8a486cde11be91876319861c842331f41088c7e87d739941f54127946a15bc10e8127048227221a8cca30a5e1c44595897c869729a41a8834a864f28d431981871391021e01080a9010d035e51a8327063e010406b80370696272417f84a9030e02c452c462f81ee03c44b142898ca218ba13fcccd199e0a2413f479598ae28c4388897d0982107620e8c7c8ceb398433a8e628e4f31f43b68c7e87e725644878e59076239a43a8890c830b10cc1f9400f8026003c0c246258c4a28ba37dc0ef0f2a1bea162c7270589083e10782c48e531c9c39442bf841e1ca20d0c1a1057d0ade0d082b68e672cec3994b959676373259fcb3b1b950a361468b3e821f043c59f42b199e60ac259ecc89167914d629a8a348a1b143451c48978cb20db444b4b618cb2225a59bcb95146d2c5e0818b3696072edc51b4af996c228b23bfc89f0efd0f3e1e78a40941f087458b46618cc228fa42bc857147d24161e4857906ae10cc05682f30781081e1038a40836f008400e81b691af241451b46158a0e1852444cb031479116622c88d6903b207451945ff8bfe28ba2e5c5cb141d1d063a088888dfb2be450745538dfa154a29accb90f262be46788ced056214d2598c0af023d016e04a805a814b0db4544408b81be0294045468192761a024bec97d0aa506960d28b309667026c067413b945e04ec599406f84c201bc1344bb790461df414c4bad99ae1bd209bc137145d172e5d68af886970d2c25945a3945e03d42e542978b460a5a4e9c9d3145919263138648829b1d140a64bb5889a1b8a37ec6f108961bf2357c3610d5d1cc62d5854f0e61221e44382de968336845a049058c9a20944824bb3845e19b25d8c82314252eb65d68cd6819303241df4baf86ae103420149879492290c17082e290ab0bcc42a43d5816e0f52300cbf9027a2fda1f5c19f0a9e068430082bf07d60ab2315c703130d1836315860c970f2e1c5174bad8bea32e25cfcc57173e28c25c6cb8d0aa52eae5e58a2d18ae28c45178be112620fd25d4c03706452a7654e8a34974f256472c48978206193458983fa9127365444b8d96869f224c1a7855316e22e365bd86fc8bb32f2c62b8b8d089a00142ec4a219ad628e46c0834516cd226e4358354909736546cb889b1095197e5a08a210cbd2e966c48b889747283c2258cd681fb0d5c07e83bc95fb29042b68afc9743066c0c74b9f87ea137a5ceca3505360aa25cdc63316592e666fa8dc71492376c1708a4505c52e5e67882b0954b39845528e62920b1df440286ac87b30f644824615882618525cac8230f1a284a2c1c7e10b050326558806501912e4e05982649723321c59e4b8f90e627f25c6cbcb145a315c518844d07ea21ac2d44af584922bd24d3c33d134d2e2e4e68a44883b107463f4b899b3e2d025c3c2a104f92e0666b8b8086970d2c5344b858dba1132110c221044605e229ac76f052e14d25c1c33d06152e066c48ced052e35ca3c7c78f11b12dfe54f8262951310dc31983fa93f718cc4fd4251849e2a241284b7d889a32b24bcc73f064d25de4bc897709ad2dee22686ea96f3283c66b844d127e083256bcde71bd221f448246258c4a2b5a5bbc60107d52c2e5858702920b242c4824b758dd61c4248bc91716812b564028ad496e72b7c00289fc96e331f463f820d03321db2507ccad141d2dbe00285a8964b00dc0e44a0f996e283c6608b249533376c5224a6599da0a5a045c08f011526661df8ab1133125fe5e58a2d145e2f8449886f0921b16ac48648858ab2292a176c2ed0d4d215655882e48c2b0a4454c45b3910a2d02193c32714ca0c92232ca3d0a9a05cc28284650915136e2d98552829b21544bf4131945a184c26d81310c2a05341a44b6d946a02d451a8a69053a098a465ca331046232a5b5ce610fd2398a4d8c22f104626c451a8a9f016a098a5b4c37313fd2a5654a8a328e8337246ed89870e8237c2530ca6114792d9e37f870296cb17b451e4a5b9482279452d4abf87fe02e4531427b999a09ec6674a1f946e1e4450f43fd87fa2afc5a841d783ae17ac6e985f30eb12d8e403858493232644526483b9b2a20ec6cb4b618b821adc0e64493892628f2182c36d06092d7e2a581cc8c5f1e3c317456594621d8c2e08564969b31a45a68a32885b10b420483fe96bb29c45adc0bf010d2d660578a58910b360451c8d6b068a22121fec42312660ff2317c62f14e92d5e1f4843711c92d561498638969b1b7c5a64b538632184c26d4b378c9a196459b4b51884624cc1ff477f909e1dfa0aec94502b92d3e305862d0f151cc60cf86010e610f4e6f383d31bd12d36226890907e9245e6c08a391aea362448b48e591b623925a5c0f511c927366f38de910fa273409948d98c1623625a4c70d12c52d1e42784d68edb1db43b981908d3b059c34e4b45909e239a586c57f0ade198a583ca2f104e0b6a56bc0f901ee152c3208ad711b52b7e6668283199d172e2a587df0b962b7c3204afd86da0752545c84f0f01041e08381130db52a0e0cc81908bdb05cc2f6487986ae0962430c24907f501160a9812d032100c601880448e031c04381484b9126)))) (q (q (ReplayFast.packedGroup 6 0x13dc1d88173090e17b4247848b1552394424f849d062236f46b589d10d3a284c1c48165100236546cb8355112622641ce86d6871328b451a87911466208c6718a13141a28146fe8d7f18ae08946348c7317960abc36e8b3d146a32dc0878cb1198a21c400584d5172e0b1439783f7147228cc3b78d8d1b46111459f8d891bbe35cc39c8a650e7a1bf42ec84aa86230d5c1c483bf06220f541dc40d798ae08946348c7317960abc36e8b3d146a32dc0878cb1198a21c400584d5145a39c451f858d14821e4451988230a2a35fc51c8ac71d3214646e98a3113be2aa439f8751194632ac6608b7905620b146b584ff0a561a743b784e119c616c4509829302ca2b946c685fd14ca37f439589ff1ae61fdc5448d890b4e28bc5f08bab0c4a1ccc09a89310bba212c39a879501ae2e2437f8dbd172a1c0c43c80951bbe1d040358aa71bea0b7c5218e3f057a0b8a06bc3f71afe36346d18b3f1bbe1ce45198a35104628e46b98d8912f22e242ee8dc70ef628bc5f18ddb1492035c170862b05c51d4639f8a31146a28cc51f858d158e29045168823100a1a7627f869c8e7f28cc51f8ac713a11be65178be301ad18ae52186ff0c551a7e27b81730aba125234ec4e10bfa2d841d145b194821e444118a0d040e1d944b0895f0b6119764fe800315bd176651988230bb2177651985d7026a149c36d42ad945e2f845cf41a183420ab22ecca6d1685168e51b88050cb21db22c6ca31000e28f422e84f714c112ae5f185d8888f28cc51785d7129e111c423858d0cb9120e10e84aa888f209c38c87ff0cba279a1d5c7f709c10d9607985a28697199422343499be20b7a181c74105bd0bf644685a8859320041a442b5903236320adcdf305bd05463ff886481af32dc51a8ca318d2315c5e582af0dba28b406b8a32827b2fe42418bf6826306ac34e410586b60eaa06bc5d90dd604f2003ca3f158e001a068c77d0f961e8a003ca31147e28dc068800709fe1384295895115c228cc3fe8a2d100a1e1c4ff8859173628ba003ca3f01a228dc0a88007158e034e6e98a311ce213fc270852b12a21ff46b58ce318ae08940878ca3195e2f2c15786e118d21b7459e8cab198e17a45cb876f0016135415f8a33146206b41b68a2d112e18546fe85190a2a142c28989ff15fa15b46bf8b9b02f236345178be11756088c3958931104e175c48785dd10de12ac1b28a650a8e38fc6de818b1ae62ce41fb84911b12084459f83511bbe1bfc39d8b410e7a371c3bd8ddb149227e439f8a3502622e4a003ca3f158e05440688a31147e28b451b80d712a228cc27f84e115c206b43fe852b0c2a146428a850b0a261dac4ef815b0ade087409888c50956151c38680d301c60a2c003810482b7277c5198a3510460e843c8836115022a8420b8b490b9e056a003c9df0e1a15bc144882307421e445408a13082e2704317877f000e173c2ea8b4902f61be437282b482b7042417e4151947e145451c40d1947e2b1c068413184de0d2a068ca3f146214ac27f84e1035a0c044ff8a3f0a2a28e45188951146613fc27081ad146e1ff42958a2d1266196406b851902f2088c0688827129a193c2eb869f141a282c50381510db60bdc0ad813081a328c451f84ff09c2035c51b8a2d0a5606b428a8a3902f2088c57089510a26142c51989330cb228bc3198303141a23c44958a3507d2251c2b788c50166101c068844881af28fc56380d6856f0adc16440d781ae28fc51884ff09c214ac4a88a37035a28cc3fe87510f0a0c0443b895114661e0c5164877945a201442c8a2f13fe2e6a3c1ca370f0a2014429476d946e1df441186388ea328c451f84ff09c206b4295876a869f35ac5c48b411b2a365c1a786fe81af28dc62b8225021e002c6518caf09aa28fc7388a3109fe35ac28c8ac70a2e145428585130ffa13842958a3318d228e46bf8ce3035a31cc15f8751146228fc27f8ac709c206b428a8a390a2e28cc2958a370ffa21dc43a876b141a0ea42f08a2f145a2cdc06b47519bfa28b430a8ae117960abc36e8b3d1956331c2f48b970ede3634395876b0ea2277c27f8ac709c22b8430a852b145a06b428a8a390a2e28cc3fe85130a1614643b684ff158e1384570852b145a145451c8517146603fc1d0476d946a15bc10e88c50956151c38680d301c609bc08247519ba615b44ff8897173605e45178be11756088c41385d71262243c3c184ab0a8a0d945328e3f1b7a151c0c58d7307ee034c2488d8904222cfc1a88ddf0dfe1cec5a0873d1b8e1dec6ed8a4913f21cfc51a80b304de099239fca33145e209c1d188110bae1b6c09a88f10c4a28244258e510a4e1c0c72c8df10ea61d445218b3a820b04145178135160d041651a821d0ade112459389c881ff27fc5444007853a145c519851906ca1b6c0c5876d04da001c07f810507f5035e51a821d0ade13fc56384e1035a14ac3fe85130a16284c30a8ae10bba08bc2a380d70e7e10241548449164f12a45ac476b8ada2c9c1814107820e06423b4c7690ed629323cac6eb0e2224fc3ca413d8e22223449f879517f22fdc2d4813d000a2b7a5d1c80510b12e660ec86dc971f368c59f436186c20cbe2068a8086570cac1974b7997462de466b844d000a2e3a59dc7590eb7391c72a8e6b0b56067c15b875b059125e66c68da30e661cd459d48318e22) (q (ReplayFast.packedGroup 6 0x202c38980830fe10cb6196832480d328d40d985630b62150c445806904c114de7318b6b12d2042a0c2c18508de28b458b880b01aa2904506805f0a3e11542368a4f147a17a44ef8a2f15f2299c21982f307f61014211872310ee20f42b187150e2614dc27189cf0af60c4c46f88fd0676013c1ec4723845e20945618332810724a442786ef0e461b14041889d03990cce51a818908da2acc22b888c830b28b406a8a4115f6202c58b851f0bba18e420a81b1141a017c46985e9145e20940bb8a3481ab0354506875081ab0354517805f06da061406f80e109e20bb4199430f92720f32135c5010d2103563a88185020611a4516880b15f6147c2ee8639104a05dc51a40c3945a193440583df0105026608587e8810728b44058b5e80bf147c47d8a2f0882015c061805f013211bc06a8a410106147c47d8a2f0882015c02f809901aa2904506830f05e60cea041c455147a277c04085f106e2081c220809905e611b419d8633061a20e2040ca2f0882015c28f8a35016a0a845c381210bbe18cc040808304d607c402484b291f723ec22a805e91f710cc47d8a3500be11bc06a8a4105b2147c51e89df0d8a28b4405864d15f215e41798189095a02ec26787e90032219247dc82501aa29043c8805f08de115451e89df12f20354520805f08aa28f44ef846d05e610cc4128791013211bc16c851f141a20f433e8a2d1016193457c8a6711ce0c3c19d804f00aa0f6412488fa92f320f4323430f861e0c34271888f080920f645688ab0fe221dc516405f82ee017a0b5c21902d518ee31e8ae70c75032604980c880bf147c2ee8987146a20f402f488f86de16c2100c80b0401017e51780570a3e1104179833b01860354520879112f21d3451e888f145a202c50986ab045e040c02f474d94821e44516880b0e99261e06a8979146a29043c8882512fe28b241ec0d5148228d43c8897906e228b44058229962e1aaa02fc83d00be08a24bfc80b134925e606a8a410a3e28344a084150d2210cc0d88249062e10123f5c54308a114de52087eb083214dc33e48e5854228d2461ca410f22297a327cb0f0c9d227e6e48a98913b262c47c48998312276a449ca2f0542015c28f843b0c66177c114883d163207c2446c5b102f201541b3474d9482277c323896112be080615286aa827728bc21d82a100ae29044ef8a2d1016147c331864b123a25844af82a507520acc2df8953039a1d3409d88090412031e100818e8177031c05d488b845e21da05dc0bb095915d60d38ab6801315d41518008823f2ecc08f4877901619341d1486787623992432c18f05ca013c19d47fb85420d9a3ecc1a7156910662b184188f97158c42b45b1836616c2044c089012626e2136c17d04d91e56259826c8f0f24545c8477f8b82073408989528efb263c730475188d22bf206ac46901aa2bf239fc21f0c71031606284b28e07016402b863e8dfb069c57746d7946a15bc0c482608cd728f446183190dde19aa34ec8030f021aaa14ac4ff05291a0e3708b9111162cf20efc82503bd003e2b6800e818702ec061833a8c57267c34845ed836605e22eec56308290cce28f89410b621052198c585009e0d0c19940d588d228b42f686591266229c506880b0a3e105434881b10ac61f541d189c5136e1e441178a3506621404516865910160b643ec8af90bba28f406a8682866328bc315843b00ae177c00080970752247c198462b945e015c2b88b87016a005c31945df945e06cc0d881790c662cc206ac0d50bbd17b6234851f082a1a4457185ed145a202c28f84150ac62b8c58b83a3104a05dc51a45ed945e0c5c54045e988762cba2eec825141e28d22ecc8e714060c622d8c1b102f1169e22e86908a4b1e1440185198d562b9c33644ab900a127e32c86aa8563335c15842838fa22a4414144918f7605e21bec2af06f9123e517882511c9122e28c8a3e81a7034c28b8a3e88e7368c3994471979628b45178be112fe24c4223c7110bea0d4217ac2f50ff50e761a886f10bea1c421bec6e11721034e51b80d3146a1e4457e8ac7147d034e0698515147d0ab626080d7927e1072069c0d701a622741568a35146e149451c839d06fa111c23984711511111e06b80d311422bf2069ca3901ae0ab41be8a33146e15b42458a31147e111c56380d28917229c0ea8ac7147d111e1be8a3f158e111c4ff852b151228ba223c9d1174628b21cec89f088d0ab61568515147d0ab651a80d7146e290451c8ce31afe22b451988ab0ffe22846e988a71bfa1e441b88e991046149462b822518d231cc65b810f001628c451f8e71158e14ac3dd8a2d17962a245098b610d3a2c041568a2f141228143128805167a1bf46568135126217744258ca31962299466385e9073a13546ba8b971b120b1440c8d6b17121cbc24886ff172a1ccc3818ddf0e6e1d046fa8986890f04cc6f84445947236041a28ba4873b2f2c6348a33196e28d45f08bab0f29035e1ce80d7146628d45188a3f0a2a2b1c51c84ff145a0e8429584e1035a092407f43d585f20cba1dfc3190ee20f8a1ceca3f01ae28c42c68a35148228dc506879113ee24f4325846f13be28f42f684f7147d0e264ef8b6486230a9456c40d781ae28da0b2c8671431035e7388a35147e163452087911466208c28a8a39158e3a6428c8dd3146228b406b8a3d1c82) (ReplayFast.packedGroup 6 0x93a125c09b04950f9651d855707ca26ba161c2cf05851d460f6803903c9100e081865908051d3604d83c907291bd637a8a408b3f28c4405870f0b3d1d26518870f00b9055651e86f313c20552391caff14691a7651b8a0d0f0a19a434e47079482283445986f591862c2449e452593be1492376ca3f036211dc21c46e9941a299a347c6f313c21a3a364ce99052d1a2651f84ff101a0d02341c09b04a11a066f0873b0e7a1d142db81a10e0a16ac7348e5913f229241e58df48c8715842a8867a866f28e41f484ed14d60cda253c99f094d188e38e8a36873b31a45198a3118aa186c5c242fd873a0bf438845e986ce07b401c88cc84eb09d4532454f96ee1d74433854e8bbf37cc52145d9946a02d4513426d84e209b22e5c46314590dd63f0837489b313fc00c801b09b1172651987a9031e05fc4dc41698de605a22e1c1a7101a28ca27cca370ffe1782173ca33034e147c17343bb903620a41f140a18a2e247203cca3d02e613e202bca330a3e015c050406d80f201b41dd4393947627b41c9457f99561e4c66388708afb0a4c10f86aa848f01642eb82468acf040c1fd453b8af20f0229bc2491355142621982f31561106e20d820084eb0abc3848c73172232b428485cb04e914d6178846b164514ce17889aa8a531ffc5d843f39cd216ac1f9452594822834453864683bb28d42a184b303b9127e65c897c889b28f422a84f310d9106651f84550a2e139a1f9c7070e0a0ada106c6230c85031e63e8c7f041a28c430d8a331122031a134ca3502f2150c0c3826886bb20142ae809b06730a4c4058a54839328c4149817303910cc620689a885df0d5c3d042e783ee013c0f442979ca20fca13ac2af0e1231cc5c886dd089a243c651852f052e2cac37a41c38032006c00e8566823f1f840c740698fe2149202fca4113be09d2007c00f0a3e10640e18a2f00ae047c007806900be28b4405845505ce288c51a8b8702d618ca061c80701860cc2155ca3503120aaa0e1c00f08aa05dc0e14229904e15aa0e1c11f0386290403487ef1469047e0078455020608a45178057170e08a40e18a41146a1e44517843b00ae040c034805f0a3e28b440582ef136a183c08f82e7016216c2177c4f5001d09d63c486468453193451641f188462a020e1c00f10ae06c40d98301001e070c2a6821f08ba14ec3c88a0f1469034637680d08387003c03487cb145a202c1b68228830b202c24f41838cb21f5204cc1891469020651e80990b25003e51e800f145a0ce4040413b9482191c331821f0af9020609d8a2f0876015c52089df00d2147c179833b067a0204517880b00d20dc445688ab135a1fc451a8b61144502060c1846f08d617c404041839482277c0348177146a1e442f8874d0c96257c4b087f1054a032c3db8a74827728bc21d80571482277c034851f1142230c51a8189054204ec237846d08d6191c586821f106e134c44982e505d20cea09dca2f1482277c4508069118628d415081890876015c405805f0306257c4b082a5030a0ba417785df06ce1c3c31b89bb0275061652089df114201a44618a35031228bc21d80570a3e0d740e1833b0e2a0cf409d4183945e230c51a82a10012062402b880b1482147c3238663161a087c2be835d018220dc5ce826109a609d41778185015e224c17285330b62060c31481f102521c3c3b386c8867310cc0078a41147a277c19c846f00d214a433185f1146a15fc323879b043e28b428f82f308da11ac0c484ad0fca14d444587f1109e1b1426684cf10c914d63f28a35100e098417280b3067601540bc45338b860c8c19284090a6514a619c8a2d0c9a003c520806906e2228445688ab0fe2113c51a832d1116201c219851f05e611b4235857915ea215402a833a889f20943c8897e867328b4326880b001e2904034817708f628d2199c96b12de1a1a196c21f08c50c4e73189650a6d0bb6058826085cf0dac17640c3867a030a007c46905ce28bc220805700be147c00782f316d20cec1b6869106261e8218ac947161e24aa173c469145a01a4326880b02ee1d4423d8a34847b267434041dd814e289a0e1c8c3146a29044f1835d161a192c3cd8788830b069c3d481f082931dd43bc819081ab200c379868881870b9c19c40a1854218a2041c87f16a6248a034c18500d2215c0d981b1049101a606a8a41030a0dc457d8a09140a283474c851f147a277c41c846f014211b433e83150af611b40508a3d13be28b440583710a3e27bc4fb8a350312070c51a818908da02842378a2d147a202c1b8851f169e1bf403485c909c6030c17c836303260154041888b066622340f885e90d35030e51e851f0b9228b4405864d15f211bc51a89df00be1c342ec884f0fe2222c06183330b8616fc0bd823d0dd22a8c0ee81490e9214a42278367065a2d420e1ca2f00ae10ec31982a116a202e42ef836703e21c342e484e30e1e070c3f443159ba60d5c1b782491b7a16c4271883d0a3e138c51e85c908660154179833b032611bc71f8e5117960abc384810f001628b44058e711bfa19344988af90dfa0c4c1a1831515ae2dac62a83ff1ad62af4341872317c232c467188771242135415f853513e21e3c041483d945e18cc55e831b071920e60c2851f128210540d882488fd318bc2b2805d032117a63b38aea810728b43268a3d13be))) (q (q (ReplayFast.packedGroup 6 0x28ca013c027147601c44998a2c80e3009c51d8427146628dc0078a390cca28344a6821f114e24ac43a8070812711543074071819628dc516880b0b32118a013c047147a109c5198a370cca283401388a7066210340218071147a01e43cf854280e328c40078a39145a24cc31a880b0902193a013c047147a157416b84f5084e28cc10c8a370cca283410f8071019608bc1988a6f081a117c0138025071e16f4244817d012607ba038c047147a28c403c88550a85011e0238219043605e421385351465011e2138a33146e1994506804706e2229c45e88bb04560cb45164047897e087451b8a0d043e191c4ef84271466199451d85610cee15ec0d98a9f0a2e06241c3804714661994412825d0f7a016447f863e808f070402c804700aa00a447f81eb0196131c117847d04c602dc31d8357016e28e40c489df147610340c98071045a10341d28406845b1c842c382d1174107ae5198025147610340d98a3109fe219c2f7853f0f51070651981890a2e28ec20681b3043e0d9c0f58a2d05461f1c40582931462070427f803711a21e3c41583f904620f94116422b947606cc51884ff006e1f141158353146213fc0f981ca87e739643a383f28bc3024c256458793be15841c980a3145a161c2a5817b04672c3c3f9407193be28ec04d807114f508b61ee8a76845708c43c7822d04560e4a118c23104660e4a25fc4271466086c54f8a370cca283410f846f0af202840c48a3101961fbc11784b704c5056636181590d4112de51981890a2e14d405685b10bd10e3e1188233071d11e6237847888a315e44ae4427946e283410f85e10e1e28c433288270d110e1e51981b300a21fea1a6c50b096e12c20efca2f129e077a164c12f084e240c0c841c58ada0d320cbc021004628e417282e90a2a07120b1c1ad11a1057e5178665129a047204cca3f146e22b445587f110061e1437989e1145a185c1848197145e057c0c986fd0cf6058c41280991465058e3c286fd0cf608bc4128a3308a228d429a854282bf065c5178a2d0c9a0e1c5028a090f0a1bcc44086e7115a22ac3f88a7f0286058c45586f3115a1fc43c28a7f03161b9c5168387141228140cb8a2f1102278445f8939097e28bc3c289e11336057c517864d0f81057e526815f0d8a1fa416444bf82d2262422a84bf12320b220b1c9d30086058a164c67b1465058e516864d10062be430b87850de622044f08611144a0b240c886bb10a2058c2c8833102aa1b144cd899082c7058c0ab88f9133626220cbca2d0f0a1bcc44088ad11561fc440188a1114e0dc421b869716c22a044c0891113a616fc4ab8a7f032e1e94319853314691b9e45688ab0fe21e144b089bf040228b21c3ca370f0a200c45688ab0fe219b41178519145e1bcc4f088810c2e080418489610dce2abc0c587a5070e098a2d3ca3f09ea169a2fac5f50fb628d40018279031d07b651981ed14d607ba487c7751506031a424c17b10be199a23bca3f08ee212247ec45b0006074a1e2c437175d0ee617583c5077123ee3c48b2091a72904455805e8d83115436048cd816e18c413248c190720d5229fca3b06ae1d3222fca3d14760b5c17c83910732025422f853e84c32dfc130416982d228f2340cdc70d01228e52183cb1be122760568b32912725cc4af896d039917960c581890bc901b6036818e839b28c43f88686825707340958a7c89cf28fc28b846909cd22462bc8af4911b28fc317800f146121de51f846d082921c6456859890df29042348afc8803040c3268b130801100e3268b130805219e0e5802503d10e76157839c8ebb15743ae43f592420fd4518486585e60eda42bc24915110c7e53182d9063d1a4e51880370d2503de51d80f101ee0c6445086a8902f112c2608a34858710dc556428d851a31f4087822518ae315454d8c7e8187030c51c409f813e0b0a0eec01503b91dfe4468a328cd71dfc5184491918219aa241c2490921049e0938a40858311a42414275858209d2294c529146d020e0418a3a8403080451b476b8ed62902164c2c914591d363a68a3a8d1f1a3c51e40a1814228fa3fdc7fb14650ce640283388393202c0e445758a2e15d23ecc7d9147d08a63268228830b061451b41df83be28ba37ec877146d12ae2558a368cf72e8c51b462f8dfa28fa29cc0f90c5d0fc652083f10a711186520867b160a191a205c40b148105ae230816a8c7718ec51747d3944628da11ec81704790a0e3e982828a33146451b428991460a220e9c1d31bcd2156206879e908b026c1c9483d803a006406348398046007c06343b78af20eda3f4c45504051f2e117882504c11ae651d82d1078a1c82302c8bd10890b2635c82c88a0b28bc05a8a7087cf28f40b983e6841b181410643e78a0a0f9a3d8ca3f082a2a5c348478f8f6228c226ec2d90596137451d476790161d22215ca3f0c8e11bc2154421947e191c23784208def00a42a146e5844221ba25ac19b08b50e765a6839c862328ec16b845282a31bdc372815080f328f42ae8078859f28dc3c2831080f328f41678078896312d454984b080fb025410d824c80e301f403882628d3f08bc150891b145d1a6613881f30d31068e13881a2849709cc12542d588aa063c27982d50d3d120e2b7848283a737a443e81d28c7b28bc2a581910c4e18f21bfca3d08aa12e41bf475d8136) (ReplayFast.packedGroup 6 0x23f46f848bf945e2f8449886de917b2dec48a86d4917328ec4f586a88ddb28fc28b86ec9087202c2184819903228da1adc8f30ed20efa110c35b0ada088442145a5854a202c2d240d581aa28c2456c18715192296370879290b70b643dd48498d022dea40cc7f10fe5194e3298a748e2f32dc5bd43ab947e13fc1d542b1946a32e42258cc1056107660ec8b91167a2a145cc45dd8bba31cc59e874318ae2e621beca3118aa186c1be46978e2e1a5a107c00b0dc213543c9820e835f17740d7480d9b4a2cfa3d9cda517291cce6d287328edf368c5ca469d90321a72384c8191b1d1bae3b7869c8dc73364532428d851a32c2087c10f195d1b860878cb08017043c00543f587ea1b8a36ac3f50dd517a61fa8cac855f0abc37044b7855e1c220ecc1d90dc1127e280848b0d21081e2f4817a83b71b5451d409f816612da04ec09d013d01fe00a87b280c7127c51f4061941a081a015c1db005601fc031806085930b2451d4809961e2122200c6590801077600c81dc8cd719ac51640e581ca28da3f4ca0d14a51f664528a368c23216c51f45d98fd228ca049c093147d0c161828a4084c7145c13145258c2228fa071c5251481037607688d281b715ec2ec40d981ba038c06d80d916d9016e06f805a887f10fc517401386de004a229c8ad08a517262e48a328c8308bc05b81170c811196008846482a325840a8403181c200c2083c11d020d1cb638788af071d039632a80e48d2f135434b420f972e083a34bc72d041d17760ec87088b9728d465c844b0bb9139e16883908963115425844778fe21f645184475826211421f8c4751466139c450880d145e10dc4e389c3115a22ac12d80df01c228b44048529146a15c405a83f088eb28fc2e58477147e229c4068a2f0b960dc4544847512a111de27f847689cf28fc117880d114e28bc4e389c309ce0a64081869689cf28dc45688ab0ffe28cc2e584ff09cd203651b85cb138e270c406864d1459203651f8469101a209c4098a32901b28fc234880d147e13fc273480d9466203427084ff147d229638c85e28f671ecc3dd476797121bfc1aa88390aa5172e51889c71386229c45688ab0b9628bc29786968b9728dc3f88519101628b2297c1030b95111e297844680b70d8c02d454f86ae2d8224fc4ff0ecd111e223849e833f28f47208e45114a16ac0cf854f0341227611780ca8d7328ec1ab86b8910728dc3ff867a90d328cc1048a33054221a243aca3f0a2e18ba433ca41114227dc205420788de11a410341c586da0712431c66d15d218e242dc4f7034e183a2e8ca2f0ba2209c14b47d787c61f5c18c484d88de10e2422ca370c9a1fba3f5c5630e1e0d9a3b9ca35031214d43f5465f9cc2398c4cb84cd18fa31fc41e84d916d628c43b981fb14651116222865f171117d613983c9113906e629a85f48127145c049406380c606e2421c551105f11a42a246ff97122d0458d86fe90571c4441e877916e5202610f821d044228d400085288ff7290445c86f48f5f28dc22b800f14651e5e10f822f0f5e1612232ca3d002a0b3423244538f2e2362153ca3b012a114a07ec2a701f90dee1b1837b14ae28ea273ca3f034e139a01fc03f00662022358c3e107b629da207c55b0522103c3584013802a004c4fd45c9834e008c00f801b0a2e17223f9ca370cb228a23f4ca9515da119a3edcbf917ee27a450884ca8fa3122c02c888304890496517843702491ef63e8827714691e966f389011bd11cbe6c08a39068a1cba3cfc2d3031d0fce4fc83f28f1f28ec3c7858c848b28e421982448ccb175c332478f85b2135a176c57b13ee0bb22c8c43706d60fea1c4ca3b0b221a9416c838889bb0b3426e8a3c89f328dc1d484f88ecf1fdc2714743946631a430d863a8e5b15fc5cb472b9576164a096c153025a22ba373c50b0a26292a36ec3a904511b561a98845031d0e761ce86ea82fb05f4519412b926604aa298c46f0af614c420546c395e228fa25ac4b503a51aee51885bf12a51ace27a8a3e89630ba425d84b08d3b1cac3968b1b1b191a264d18a2e8d030abc36e46678c6219964a786b28c930db45434645947e13fc272463f953a299231dcc731721054607380eb01de1e640a84611835a2ada2fac13102f1098e245851504c628e22f7cacf096517a642d884d0ccd17766628cda87bb26344c98a4c819f04e41ee80ce8b3318045b94587873a2dd22bac0b50a1d14fe23784e08a5b1fc422744d98ef2243a25fc0f1097d131e52e802906cd12fe0798b4a891b28fc28f862e86770b9419d43f18a1e25720f9ca410ada0fc20bec17d03e607b2244c3051481120630d8a3084a7094c27f84d9134e063a213c427146511f651f85150829059e09481670d0d117e51a88250c621b52213c52303c90cae1958a40880f1d9c518422d8c2608b21f2ca2f0d76250c322438f8de61d0a196ca41141a22cc3e74297908628ba13dc57b0a59098e2468a32811b27a43ba8b6f018d0216046808503d9097674c8680846328ec1ab882e845b1ad447a8648845710cc5ab8a3883df2744519851f052a1774518416585c20a5a083c135020d051e05b80b5145e209c3328164828b05140a387a283d71ec443184148307060c51b41c1955e241a038c8bb117a28dc3f8869c80d309ec2fa404780d228da013c047147a109c0138a310aea)) (q (ReplayFast.packedGroup 6 0x264140818300a2065407686510a221eb43d3839b0c421052028c061145a089451d807100f628f40e08099145e20143c281830de60a044f0843700a2040c32a8b2d0f12017c33e87ed0f562d443598a7e80a3018451f8a2d044a28ec30b807100f628f40e08099145e20143c281830de60a043e489e103ca0dac1b780510b62171a0f2c1e515021704211804481cb1e1407288fb0faa00f2112c061010e28ba0e0ca3f0a2e18bc518418391ca0aba03dc5b5147d014642b805100f502ee25b8c7309121b7c12a822480e321bc51f4061945a201451f865900c202ec506878507da1e0c038822f0f9e0b8c51680bb0f0a20141f6822f055e070403080bb141a1e143348a2d0cb201c440283ed0306278447d864b0f6e18120c1ca2d0cb202ec5068785147e018403887cf0306145c51e84f50c1d0b8e51788d7146a15e404f80270555070605d8785145a28fc0c1803c8177290451f8469007a1bb40d9876a80c328fc28b8a2d100a28c40d384ff05c628343c283ed0f0608bc2d78061145e235c51a85790312009c3e587510bb602cc04f818f14ba02ec05e8ba880c328fc51881a7145a0b8c3c18785100a0fb411785170b5a16bc50684ff086e0abc0498a3d13c2018451d8357038211bc307406180c21392171ca31148228fc234851705c51dbe3ed855284f32d9c2fd827906a9121e3ba8779090d1cee6e9873a8ed3104c202473b8ef616046ef46ff9ba61ce439a8ddf079636f40f845818ede23643d943bd8b021e941de46d397f21b4c5fb461d8efa1ccc52643c18d3a13ac1fb83c08a4f28bc05a84370c390f265fc8bf70c021b4c56b43bd8ed2149a080cbe302010a1e7308e630efa21fc33a8923132e265447c83c90b9a08ac14383bc8d7f35fc3148a3882031f6c26d4035809600d408046b3909e2b1234dc83b17111a566ba8d8908891a266b58b668c230d5c21b89068bf7333c3de8ccc8047008c010858e81e303c4079824481f703e407d82448b8b006400d858e8b6b115410144eb9ad607c226ec78910cd12c651f851708aa1842244c7870545121e54880c688e711cc52143ff9cc2398c3be8923132a1afa0a6ce511b8e2aac6ed814c865f21fc09943238a2e11a4171c1a709d5034607980fb01a1053652489f905c60534521887f090d0a7e5188c550eea23f207ec29f01f90c8651f862100790a665da83f280f701ec42b41d19972074451a42558bd224545be41bd837a28fa112ccc107e5084e08186aa80d30d5403442098eea16a20f8cd73024107960f88694811b2df404685e883a32df42584183941a060a0e3c5b50dfd06f628f888c82cb159c3554123946a145c0c485790f7e0792090c7091019028e51f8a5d0141021e1ab832e80f710dc07081b30d362ebc1ff80431476108c41940658c660f12024c20900f500f651f84690b8900ee51f845d119d00e62bd84d30b0900ce51a8019010d0076518803d006628bc00e80df01c2290451f84f1043a122200eca3f1462007427f895a803b00cc51f8a31035600b451780df038e28bc3008a3f1462006400e803b0f5228cc0198a2d035618cc0008039009231a4311810311e232e45e58c5717c620f46718275024635d409082cf1946112c147822503b21b845cc8b7d03fe2e5c384801b0b1e2e243d9800b09aa0b1434e8229037a39c4032821308d6089c3d885151afe1c046e48de10e76074445085f3064236f43aa8d6b0bf60c8c2f584230812104c26e816514d2028c74c821d04a907461908a3a838f02d42284121945e28dc3cc8299045e02d4090412399c631a451983510aa62c0c65c403b946207440e38a97147d00ce5188033007607440e38a97147d00ee01c8049024500ce019803b024518a636a87111ad62d9c46082ba8bf3257c51e8a3f0d66188c04945ed904e1a220f2ca33146a18a40f28ab30bd9169651e84f30bf1039e07380e90b4917766348a330bba1b7c44249478aee0fc44ea406980d22c2a4a1ca351972112c5c648d191a239124a0c345171d12c666083f388962b421e0cddf0e6e37d439e8a4907e50da6651871685bf145425841659bee37c430382df02c905c60b8836884cf08bc411826686a70d4c1ab83c091f723ec52046c18a2e1b0249ec9e9018d1046081843080ef08bc4118077082124ae0018998924313dc49044198c421062490c1ad0681232e38788ca884b109437e491b8d022dec3888d7f14722d9c3ed82ba923328dc3c2867a921f1ae40c7490391162aca177c40d05dd240623784390a2e28fa425c6d516f627a420e4623836a188c5194107945e175c08386889087210c51b44df945e2f8426f88848e8328c40d384ff0f891cce73089951cc513ae27f84ea88e7374c3a0424590960d1451c422988e6236439941e38c9a1f5451988270452170c51840c3947210cc291824503c6030a3a1c2a30e86315a47fc2f30af2110456948fd97322dea341c2730d05177663485dc901b2e3c40688d9963636220f0ca2f016a078213eca2f00a609f2469c21f143922165be89090bd103ae07580ed0f3608022f7c27309e617ba358c555110917e651e8455092507264058a3109ee07222f8c5f10c8e087c2fc42af946a02d42fc8a9f12590a8e1578b91167a2a143404167946607940f482a30d621ea20b0c16702c11c5e5da8ad10dc6112c38b48d19486) (ReplayFast.packedGroup 6 0xe9c4208ce30dbe28c462b844b0582330416285270e42212c067838307ee0b5c38884eb1ce20fcc71f86950e6e1cf41facdc7121a1d545248a4507e90e0e5178297023a1af42fa841c86b315e41ab8437016a02e4540863305e227fc1c183588df7291437d472389fe10341d0822b150206b40d582f88df70fd45d38e3f0762103a218c82310161bec152843087eb39141cd837f0bde0fd2382c41d0e07250c5b346c7857621ac31446b79afe36241a78a388c4331a43108839123518866bf8a3918d228cc5b3889b123513565198a310c3631546348bcb1ad6246a1d2c3a509a90a6615680cf053224240fe43f39ad60aea1bfce510e9d092e7288620836f16a436a4079844e01e2067c3f3055902a639b82bc8123024451f409b94760d8c1534091947a13d451d855d14de1154048407981d228f427b81b7026201e40b9855d00b61fdc0bc8031089a12cc054809b04960a2c067837e8b33328c3888599088d1ace1e585ba855b32dc6608a3515a20ab438b46a1896e1d0a28dca411176146a347ca4113ee23a2146c28d0f250f1e72a81a11cd60f1a2d6cdd3079616b2346ce51147a39041d884148cd30ad40a643ff8e6a0ffa2dbc7371b8e16da329c73717121cf43a28dc70682243432946679ae61bfc39d848887ff1cf427583fe8b5b1cd42d646538342292426645cd8682173231dc22f0e0518863a7875a87d72c4473485ab0e6e291439e8e45074a39541f5460d96ce1d52304c87d099516d62da82a28c0f2dec49e88bc887f1df4399807b149a207c21f46058a2e2b02301cad70b2917e6275859487c3291c2c0414d948e08a2086c10d02990f6e5c183db07c2292a2f7ce511cd239ac7308e6310fe395426788d08b5b1cf42d645ed8bd60f022f4c5231309176e1e584fb8e6e243415e84fa89df1d1427744d5868213522e6c3c7034116ee39b85b7921a12222dac9150c7506be0ec8915035d103e3a7840e87eb0d041fa43ff8e8a16541a08a4916220ffa266cb11099916b62ca84fa8a33158c28c45279ad61baa27ec3671bb61cf41ad84fb8e8a2924277c34109cb2c4426ac1a1099b39a41e3448f8b2a122639e8a49082b1d14588840f86820ffe73483f5856e0f1e2d5821885bb17ac6f982dc878337c430343a592b21d1a1cdc9591cb50e4e4fc874686e737846fb43679bbe1ce21adcddf1bed002e00584d486833a642db42199d321c12083c1071465058610c816080ef209c03b43218bde28f2171c8030e5902de05b8a36855f23bc1ad409f94f2027a008c0110a4d03b60768a3e811b076404640d19006034213cc921147d09862f68a2e84bf13dc51f42598d8e28da075c0eb146d01fe1b9807e83bb00340ee40e58caa039212ac8cb1465039e0738a2c8473218c51b42379152194a11ac261146908ae1a08a3e83fb07f41fa42258c462132074c4fd081d037607480dc83fb0a8c2f4414b904a19340a541af835e2e42034c4cd132e133c03441e59472253c35041c1875a220a0cec77d0e66067426241b5831616ea0bac4a709c905a643480d4814f029c391414f8eea18a20a6c11b0d19052e2e686b70ccd04066bf8a3917c609e448d40e58e2a05d2065cb890202111205bc7ff0bc501ee3be8733046a0ffa038c2d913fd018602c85d706cd01462a98694805328fc516880500e21e1428b80510c9a00a451d861713ca01ec57c85b5147a1bcc04c87a30612018430686030f1602dc496822f0c422134065406180e21e145168805005228ec30b89e500f628fc03080510c9a16d451e86f306121e8c71f8ce31ad62f2c25b800b08ae31ac63984890dc2135415f800f1afe28e457c8dbd1262145c6fe8dd301ca193428b8785100a20942da83a30c421b0c51e87130e2a1bcc49440e5946a32e44528b970dd60fdc0c18be10c5e02ec62a8d7303e21bfc6c48ddf0e7a03940d981b511161dca072ce7113ca00f41a089011d32097c0a587670299032e361872a80f728fc51885170c5d00a651680510c9a28fc28b80710f0a0184402835700f6115c06580e5032a182401485b5147d00a651e89e10de61e8c3df840d0dd2021c12c84050b6228e41f484350d86171c48084e302f205540b4868f09f600a416c814b0a96123c5128a35118e07a40fe872081cb0144038807b145a115c0308357147e1efc20685b504b2101421a842901ca338c5e584b700a201c4516807b08ae31ac63984890dc2018451f8517019618bc62a86811262021c5f0825503fe2e5c2da8a3d0de60d5c206840507d21ba451c8e3f001613546b582bf140a282473883cb0c9a1e146fe88051ba6209446d83a30c420c8414387130e2a21343618e9902aa24a4728822b1b7e0f043ba827481cb28d42bc818901ca06d448185b081cb28d40c48579147a1bcc51f851708721b0c271890109f613bc0b482d901ca28d4389871512521c8453483c7074a1f0c49640e591162acc26340cb80a201c403d8a2d08ae01841ab864d0f0a201451f80cb0faa11ec1178a3506ce15e40c480e5032a18243df80ed147a27843798261061202dc1348b1d0a2200a411b8239175e0e941c940e5947e145c038878500f628b4028864d100a1f5435580470bf203b451e80e5029e1b0c0b440ed89ea024a03dca3f0a2e18bc5184051947e145c0388785145a2014517807b147a070437982251476))))) (q (q (q (ReplayFast.packedGroup 6 0x11540b9886d089a0a2c0394033946e00cc5068a0519c628e46bf8ca317961a8465584b7021e15fc1588a35089632e46608a33146e209c5f18a2d0da60e745d682b501e221cc63486df128635d46c48b8907c237f400582c50a4e05347208a3d103620a47388a3f0122283c05489a11ca2179c1d885790b7626c46e385b9033d02a651c8a37146a28cc6fe8af30152119c0c58579136102a651f8a2d012228dc51e8a35141e35fc6518bcb0d4232ac25b810f0afe0ac42258cb9198228cc4138be30da60e745d682b501e221cc63486df128635d46c48b8907c2002c1628527029a03cc7208e7118ae1afc6e480a90be61cdc486873d14921a32054ca3d146a283c7208dd30e760d9c18182bd0d1900ce5198a3900661d2c4d08d7f19462f2c3508cab096e043c2bf82b1146a112c65c8cc1146e209c5f18a2d0da60e745d682b501e221cc63486df19c6250c6ba8d8917120f8400582c50a4e05342e780f3147a206c5798829045e39c451f8091086e0f6450789b10b7201b44ec89dd149a1b4444a85f7008617041988a3118ae36f40b982ff1b8e19640544113946a112c65c8ca30225067e1ac8dbc8237374c39d83670911044e6e38dc91b7a0bd43804033947228d45198a37145a173c00180f3147a206c5798829045e28fc0488437016a0f6450782350aee062c23386cd1462044c3b8811b04be11542dc806d0ac227644ee886d089a293425080331272183c10d81ad08a2238c25740a99bfa35ac3ab83731492390451e8103175e36f42f581d70bbe391c1cd819f076206041c989cd01510a2e145829087b315ec2b885768643087c3f0822f13be28d421b80b5017e0dc41ab836b04920c840c98797075212145a240bf946a02d421b8533017d054608182a5078a05445a440bf86422d6a036c827045e11843238371086e02d44d88533017e0604319850500da0492190ca35016a143c38242ff946228d40988a3d09ea02d42ce86330a0a0bfc10d85430afa1fdc59242ff947a13d451a845506420bfa148c291027212e217ac07918a9035e39580d682e332dc7288dd319462f2c51681710ea6177c5d3824b0eb20bd46f386d30c020f6210ac60b04290bd66e98d7f14721d6430482f48c9f229c32745f592862d9c0b745a5800618f22ccc3d3018d0b765f182dd145d0d4e6bf8ca306a636246b58d7287932f8c5178bcb145a16541ad8ddb1b8e0f2434a459197c635fc6518bcb06a636246b58d728aa328f427a89e90c021e7c2d243c98792111a16ec3c105ba13063008ad68733164442b43539afe0d4c51c42b79c8a0e6c1bf8341056e249c10c43839ad635fc51c8c690d8e28ca1a9c69517121f6c223427384e61d7217ec601088d05c65e58681196e328c5bd8a351afe28b448d85fb098209145b380f585fa03d42cc40d798d2035c519415f947a11542ae86810dbe31544f4860109ee05c2048ca3f10de024451f4041886e02d402d840d0af226c42dc818102f20bc4165804106a504765e58a2d023a2dea067cc6917961a0451a844b1972328c3a18a32813b2e9c1d240919b7e2f2c25b8ca3021e1a842bf800b19561ad415882c50a4e0fdc65c8cc1146a112c51b80cf141a28b432c8a3b1afe28e46348a3319c62b4415a8551145e2f842eb8931104e253422b80270dbe2c7c0af8a3118ae35ac29486bd1ae6371c39c8a37147228cc2a88a2f0bae033c413815f145a19647388e51141a28ec4a6840d1b7e31a45e58be112621b7c67186b5146a112c65186a1195632e46608ad10a52371c22b8a3102621f7c0488923163e1af46b58c57004e12dc087857f056213ac00582c50a4e0fdc6bf82c1070628ec16b809b01390e0e71f83cb0af20e0c2fa8737121a160c1f9858f057a1d542f5834907311ce66e986ff0e760f2c2bc85f51bb6160c2c7841d06920b7416382e11ce211c22a8c6b5146e033c51c8a330e7228b2082c55108d204123a1c3110c411ce651a814714761efc20686b90b1228c409882ee8b1328d4506880b0e1e115c12c8853045e087c28785890e0b18cc28244cb89961c1235aca37019e283451988230f2228b432c87e9146213fc2e1822a87330f0458883a482df165452482e10ea61d646ed8a4508e1027627f8a3b081a157422a885505ae0be40bc839902de027435346659afe35ac3508cab19822b446b98d89147231a45198b89069e1f6c36f46278c4e1ad4332470392620aea080cc6917961a0465c8a3519c6328c5198a2d0c36115c4a181008a9f1c9c38145299afe35ac6b98d89146a112c65c8a3919461a541a784818902250a1f4c7910dea22dc1f444719c8e0e6c728837f14b10fa63fd8528862328d42258cb919462f2c51689430e22047643586d5109603e42d440cf9bfa28dc0488dbf147628e46518bcb0d4232ac25b810f0afe31a45198a2d07960d5c0678dd3010e10342a78a2f17c210142eb8931104e0fa436f8ce308ae1f7c08e8697172e28c4491852705320fdc27587350b2a28cc22b8a3109fe28ec3df8e71045606b43fb8221012a39441888e3f0911035e23880d70e211cb6651865f12462dec395c8170e210e9e723839b0495033e51d8357079637f451b80911b7e35fc51c8ca317961a8465584b7021e15fc0058c69146628b4043840d0a9e28bc5f083a1080a29cc2eb8931104e115c51a8cb90562) (q (ReplayFast.packedGroup 6 0x284c0d68a0d01fd022e51a82490af216740bc85430116047a038c091026e28b4019807112c228dc4af82a5146628e451a8a3f08de13fc27087b1008306b427f88a10262277c21b80b50af217f44d884a90a7623dc09c8a0d1266247c02089ce8273021c544885b11cd04de51a8a3f006604c451b8a3308de15e44d88125886e28fc27f84e10f6206b4254853680e7182c28888e1071101c651f8a37147a13dc0b98a33104e08bc019846f146a10dc05a822702620cd42bc859d136218cc0c081e1024a16140c780730272150c09b85550ab21b9c2924033945a28dc519803300e2075c518880b0e1e084c4c08b2c83af28b451b803300e2054651a856f147e11a4113821d146613fc4e887b10456284c2858ae1141a2a044178409016a1122071ca3f08d204c405f409790860db421b89df147e0fc427f8007155a0ff430f8a130b861ffc271860b0f1d001e51f80e101be13c41d587b1012e001a038c28b0122075c4ef88a10cfa28b45198a370066038c0a88a3f145a024445089df146a04c427f822b035a0f5446f85fd10ae01c447341519462167c387880b130222844ef88df010e0ff44e5815110850a2e5168091146e28cc51f803303ae038c6fe8a35044e328c5e586a1195632e4660844b096e043c2bf82b118d2021c6de825f146231542cf861b10161c3c3408b7b13022eb41c6842d02be104c728845705162dac262829d0a090a2e6e98bcb096e328c08786a10afe002c65582b1058a149c1fb8367146a112c65c8cc118d21a04519861b16f62eb473880911afe28b4671845712862f8c1e486951492371c1708ddb033e103c3a98ba707e61304522425f947e04c403a41d78066075c5188c5500da28b45198a370426328c5e586a1195612dc087857f056228d42258cb9198231a4340861b16f62eb4387880b130208fe7288113945a024451e85f31bfa35fc15a8bcb096e328c08786a10afe002c1628527029a28cc30d83b11c8239c4634815f058616ec6de8dc719c6115c2c8406d947a0ec45168a39012228dc6bf8ca317961a8465584b7021e15fc1588a35089632e46608c690d0228cc30d8b7b175a0ad400582c50a4e053451f870f1c8228f427a88b500da2a545068ce308ae2f8c728811284271964506856a83af28d451f8a2d146e04c40198a33147e28f422a89d104f2284c50680ff8b3a215a05fc07513a2283450940a9994616541ad8de71bd221f46ed890b083a02a46e3407f86061332036ca3310161c3c3364033945a28e40488a37146600cc0368a3f146a08741f889df104e08bc21b80b506da15c411a826703160b044178b29017e08fc00980ff141a187c5cd80e100fe0bc416c853b11ee239a07fca3f08d20fc44ef894711be239c16c8b6917360eac44b8933123e28c43f189ce80db00cc0488a3701c637f44ef8a33104e2f8c40d8829179612dc651810f0d4215fc0058cab05620b142938cb9198228d42258e71147e28b451c8d7f0af226c42dc806d140a0d646718dbd15a20fdc27581d70be6228439b867d1ca227bc46f883b11ce0b646b58d731b122e246e3890d14920b8437d875509aa13fc11585fd01fd075e6518bcb0d4232ac65c8cc1146a112c51b8a33012200cc2bc89b10b72338c56884b7021e15fc1588a3f01c60d646de84eb00160b1429383f7030237f44138be31ce235fc6348dd306ce075c6518bcb0d4232ac65c8cc1146a112c56884b7021e15fc15884eb00160b1429383f706ce024451b80e31bfa39c46bf8c69146628b407980f10da621cc2cf89cd0dbe16544a18a491aea0b8435b8dc71bb629141d387590ea635ac5b341d79ca2075c03a8a3483af28c462a861b0d02250c34a8dc7033e13543a9419f9bb60dcc52482e10bbe0e9c5d38759065e103a03ac437147e13fc11585fd0a662a22019ca37179602440198075141a067a03ccd7f19461a8465584b7021e15fc1588cb9198228d42258ad1056a31a403c8a32833f28f41d88d7f19461a8465584b7021e15fc1588cb9198228d42258ce315a20ad400582c50a4e05346fe8e411466209c5f18e71147e31a4507815f0af226c42dc818106b236f40cf85f31ca216ec6e386950aa2161a0cfca3f146a283c1d88ce317c63944089415f89d6021c6de41139bfa39c46bf8ca31ba6021c6de84eb06ce12242ca835b10fa0f4c56b8ddb018e18046e386df0153250c34a407989d60f846de807902be120434a4075806628f45198a37103620a41178bcb096e328c08786a10afe002c65582b1058a149c65c8cc1146a28fc5168a39012202d41ec8a0f046a16e40c0806d0ac227644ee883b00ea394451e8a2d146e28fc5198af3104e08bc054880b15ca28c40b982fe815335fc6518bcb0d4232ac25b810f0afe0ac465c8cc1146a112c6718ad1056a002c1628527029a02442f98a3d076228b451b8a3f044e283c05a8e411466209c5f18af3045e39c4634821310a604942828dfd00e628c462a861b0d02250c6ba8d8917120f8427d8551022501d61178a35016a08d451f8a3d141e10dc7208827089602a451e84550526202c518817310da007425d84f3094612cc1db8075067102a66bf8ce315a20ad40a68dd303020ec45798827045e39c43558853020637f42828ac915ae36f439a84eb0e7a165452483930682068410c85ab1cd239445884073947a) (ReplayFast.packedGroup 6 0x63c27d82eb1c7e05cc22a84f305a60d343588494811731a45e58681145a28cc51b8a3f147202440158afb0f361e6401888a1003a021c6de8dc71ce2004c6fe8d7f19461a8465584b7021e15fc1588cb9146a112c03882b507c217cc4868a4900160b14293814d0e6e0b8404b875513be1c3449a8ce31ca2087c0678be30c9a209c313854f0fc228d409880230b8a03c42c28b6b022a046427d8163011638fa04ecce31afe28e46348a33179628b43328033069d025e2f98a450d9100c60098bcb194628b451c8091146e28fc65c8a35089600ac03887990f3631a45198935006228c462a8681012e28d405a840d0f7e0d5c1dc85891501025e6de80791bfa025c6718528812f35fc6518bcb0d4232ac25b810f0afe0ac40488a37197228d4225802b00e20ad400980311ad6374c00582c50a4e05341f083671ca22bec5188c55043e24d43f08e711b8e04046ed837314920b840b78753139a177c43f809c80f328d405a843713be229c499865702f6273c00084850b1100c6015821f146e24d43f08dd3002635fc6518bcb0d4232ac25b810f0afe0ac45168a39012228fc65c8a35089601c415a800b058a149c0a687990f362bec7388a330262338c0188dbd09d60d9c7288d6b017e02a429480971bfa193c19080cb145a28e40488a3700562bec3cd8799146635fc73880131ba6087c49a87e1146a28fc67180311b7a2f2c6518cb9089601c43508cab096e043c2bf82b109d60ad400582c50a4e05341b38e511ad604c405f80a90a52025c6fe864f17c6371c6ed8c6900f2033c1708753023e379c6f4887d139a242c2c7841d01e621fc16e809c823f35fc51c8bcb145a0f045d38471074a3984731887f0cbe265c1aa85a9058d032e62b870f04b1025e52482e11b8e328c04b8ba7074a21fc32f89cd06aa17d205fc93513be1e646348a33179628b43408c5710161c3c22b8be306421b7c1d18bf90caa0a94338866f12ae2d1a018c0b5086e016c3df861108ea1fdc01840979946371c6ed8a450bbe379c6f4887d0ea6242c2654079945a28e40488a3719c600ac3cc879b15f629241818dfd019e193c5f140718d4232ac6608ce315a101065188c550c362122019c68117c6115c62b4013945a28e40488a3700561e643cd8afb146a004c2f988a1003a00cc51f8a3d04f204c407f403394623154519861b145a338c22b8be3179628fc03c8d7f146a112c65186a1195632e46608c690d022dec5d689430d2a12dc087857f05620ad400582c50a4e053451e83b11bfa390473880871b7a371c72885ba803b19644998314802728fc5168a3714663904015821f179612dc651810f0d4215fc0058cab05620b142938cb9198228d42258e711afe31a46e980130c3624d43f08551003a31543408b7b175a0ad40a68ce308ae250c5f18d750d2a0fcc03c873b06060d9c15e868c803b28f42ce8a3f08aa28d405a84f502e6097c19a8588802728d405a8a2d1472024451b8437147a28fc27a802b0f321e6c57d821f146205cc49a84550b3a097c13c8131066a0eac327808b024a004c00e823b04c900ae0158a2d146e00cc23789c1012e28cc4af896113a208045198a3f145a28e40488a37006611bc0158a35012e257c4b082a500e228c427f81510f62010429f4097947e00ac51a8a0f147901c651f89c108de28d45078a3d12c2257c15289d100e228fc05a84370ae20db41da8a0f147a14ac09289b1012d01c61008a30805700cc5168a37146601c4518802b12c2257c15280bf145a202c42940bf908628cc51b8827145a024451f803300e200ac4ef80bf1142047c71f859f19462f2c3508cab096e043c2bf82b1146a112c65c8e711bfa22842f98e51145a28e451889df1afe2f2c3508cab198231a462a86811466186c5bd8bad056a12dc087857f00160b14293814d010e057c6de8d6b1ae636240658dc70b76398c041892312ce03de56d80f6823f167c518870f101625c44b68973080e1a1c18c80430662239a05fca2d146e01c4518802b146600cc4b0895f054a210c6bf8a350896328c5e586a1195632e46608c6900e231543408a331462186c5bd8bad145a28e40488a37005602d40198d6b1ae636242bc870f1ca212dc087857f05620ad400582c50a4e05344058e71045e209c4d880cb0b720f8408f8437147e167c4b089df14621c3c405846f12da25cc27a859d017e101c34386910c660bbc2df84a907fa130c4e7411f9c7e047c21b8e610626128c28280e10a6d047e08d88531bf900ae5168a370056328c5e586a1195612dc087857f056228d42258cb9198231a40388c550d0228cc518861b16f62eb4387880b027200cc237802b00e231545188e51023d04e61098981047d047e5198a37147e28b451e84f50d2228d42258ca317961a846558cb9198231a4340861b16f62eb425b810f0afe0ac405a85790b3a26c42dc84a10c662b3c2c4811280db37f41ea84891b7a17e2015ca35016a28dc21b8a3d00e231545198a310e1e28fc27a806d0af216741178827136216e4319887b14e200ac11540bf86e2229c4df816480e302445168a33146e00cc51a8a3f00e2047c05f88a109fe04c44ef846f13a213845098a0d026f06b421b80b510ae17f4178813911ee14ea05fca3f146a04c423780be823f28b451b8a3f006611bc51e84f700e228cc29589d109c2))) (q (q (ReplayFast.packedGroup 6 0x115413c852b10ad00ae5f1871705322fe45fb89e914221072009ca3f005602441f88a33146e004c5178827145a193451a8a39006228f44ef807b129e11a416089d10e1a2c1c083848b093e02a203dca3700f628346fe8a05141228d40158571145a28e4048836d1ba6004c0188e3f147e08746bf8ca317961a8465584b7021e15fc158844b19723304517893117c20e745d682b500160b14293814d1466209c2eb8e7118d2338c22b87111462315c6ba869509fe18541f0873b06ce01fc15e8e5108d20b044178b1113a21ec42748dbd0a8e1b6c285851300f20ef459c824b04220272054c7b1080d02763ac83f30ea501ee51a802b0ae228b451c8091146e0db46e98013006238fc51e8a3f043a35fc6518bcb0d4232ac25b810f0afe0ac42258cb9198228bc4988be1073a2eb415a800b058a149c0a68a33104e19342eb8e7119c6115c3888a311aea1a5427f861507c21cec03f8e5108d20b04417822b13a21ec46de854703c60e8c245850b0a26098c6e3879b0f3226f440886db0316376c3278541077a37f459c83eb04de0aa403d864104c900c65078a3e805728b40098a2f146602745168a39002628dc5198a2f0056253c1cf864d104e175c14b8091114228fc27f803113be08ac31183a30d0a19fc517894f1466209c47588e108162354237885109d2041a04ec457146100c66bf8ca317961a8465584b7021e15fc1588a35089632e46608a2d002628bc4988be1073a2eb415a800b058a149c0a68091005617cc51b8ce30e221a541f08737147e39c451e8e4108aa0ec41f38dbd1b8e24340188a0d1bfa39442444031946628b45178a39129e0e7c31688a10be635fc5e586a1195633044988be1073a2eb415a84b7021e15fc00582c50a4e05343268e5109f637f4499891f003a03bc27c402b945a004c5178a33013a374c51f8a2d147228dc6bf8ca317961a8465584b7021e15fc1588a35089632e46608013145e24c45f0839d175a0ad400582c50a4e053451988270c9a31a427f8ce308ae1c4462b8d750d2a0f8439d83670056394403f8031141a28245028afb1bfa08ac31183a316aa200404582e119c628fc2258e7119462f2c244840f1c7e2e9c22a859d02e601e41d58dbd0aba01f2018cd7f19462f2c3508cab096e043c2bf82b1146a112c65c8cc1145a004c517893117c20e745d682b51472024451b8ce30e2235d434a873b1ba6002c1628527029a0f841b3807f05c239440158a3308ae315c51f81311ce231a4018879b0f32193c6fe80a9145a28e40488013145e28dc5198a3f1ce228d4098802b1ca2328c65c844b17c235fc5e586a119563304498839d175a338c3888695096e043c2bf82b1056a35d439d807f1ba6002c1628527029a0f841b382e100621e643cd864f1bfa115c62b8c6907621d141a081a1043216ac7348ba700f236f41e58a451bb60e0c6e440a99c7e2c443a78341034208642d58e691cd63984731887f0cbe395426783f31c8a273444f409d88ae28c2045c07b0c3a251413040799ba6371c6ed8a450bbe21f41e98753018e0fca018c9df145e209c32687d903c618dc1e880dd100220444ab817b0c9606542cb803100f238fc277407f946628b422b8c5719c6374c4988bcb07060c0a03cca2f1cc61df4491815d097d00c62ce8acd039100ae6e98d7f19462f2c3508cab096e043c2bf82b1146a112c65c8cc1145a004c517893117c20e745d682b500160b14293814d146e338c388869507c20d9c6ba873b1466115c62b8e71147a39041d882bd1ca21d1408d83411bfa28340d0838300fd004e5e58ca3197228d4225807118d228cc0458c550d02004c6718528802728cc5168a3714720244009802b15f61e6c3cc83f1043e00c400e83611b7a371c5168a39012228dc0158afb0f361e6400983f11466087c018801d1bfa2f2c6518a3f197228d422580710d4232ac25b810f0afe0ac41b08dbd09d617cc4868a4900f2022c518823d1016315423489d10ade089c6b58d7f056a002c1628527029a39c421b80b5141e0db444b8a1d1c7e1da408083a304de1d54414881b033a39441f5408b802628d451f8469145a28e40488a37005628cc3cd879907e2087c57d8031003a26dc27f8131026e08aa03cca3f002628d45078a3c806328fc51a8a39086e283c1b68571112e28f423482c1118a14cc4e885470a9200c421b8a350a6628fc09881250f621e8406c84090dcd00c6518880b00f222b405240139796328c65c8a35089601c46348a3300263154340803119c614a2018ca2d147228dc015803101222bec3cd87991142007404580871b79022e6bf8ca317961a8465584b7021e15fc1588a2d1472024451b8cb9146a112c0158071056a002c1628527029a00c42f983e10e6e004c62a8a311ad62bec3cd8799114200746fe8e711b8e243452482e1012e04043aa40139afe2f2c6518cb9146a112c0388d6b1ae6362404e8d7f19462f2c3508cab096e043c2bf82b1145a28e40488a37147e32e451a844b005601c415a800b058a149c0a680310be628cc57d879b0f32228400e80871b7a13ac39b821f126a1f8467184ff002635ac7288dfd044e39c46e3808b121a315c524870f08ae0b845f180970eaa02a410f8a351466008c2e283550b1e1e5c3af88c90fc902a65b38711073a2fe45fb89e90c0228440a0813f0cea) (ReplayFast.packedGroup 6 0x3ce327879b042903c6087800a81df196440588d30309013602683430885038e01b833f065103662c085ad0eee13f204dc40d0135034e51e8761000d033e1b888a11359032e405873e808331a40208a32802b2f2c00a8a2c806331a45198bcb1462315c3408030817f2f2c5168a2f17c21c0a04ecbcb117e28b2048c5990b29023e36c87d11161022e2d482ba80ff0f2c0358a3a80fb328c5e5868116f603d4516407595ae123a036c12b145901ae2fd8725139900ee1f0811a80632dec484811c802b28bc5f089310739001e003886f147d004e51a822f104e28bc21b80b50c662d72003ca3700261e445198823145a28e400383a1002a00c4518880b0e1e1fa44c08b2c806328fc5168a39012228dc0098791000e228400a8a33006211a43d8848b09fe08ac57089d113be0e844118a13141a0d84540870d122214e40358255007501ae5198007145a024451c8a37002628fc3c888a1002a00c44ef83a1104611a44e88a13141a0d8427f822b15c22a044888a0514121ec4245852b0b1a1e3c16c88e7146611a44e88b2d026e238432d83ef100219fc3458319077e173c08485f6807717640c84031947e28f444484650a9a169c01d87f715c2088c24e882e802b00c45168091002628dc00382890f2228cc411806b108619540158a37002628b400a800680d728fc27f8013000e28cc5168a390742024451b82891142208c00a89df0e0e1bd44338aa904561c8c502846f101e257c4b0878903561ec427482a50baa0e8c36d8801055e239c16c813701a500c65188c55145a02440098a37000e0a243c88a331046210c32a802b145a28e451b8013000e28cc387880b10461e446518bcb0d4232ac30d8c690d02338c38b84b7021e15fc5cb83a113021fa472881128057277c26e4015947e13fc5198a3907421e444118a3d045609e431181ab1426283407f4007946628fc5168a39012228dc00a8013005611a44e88e511262175c44b8dd30f22208c7388d7f19462f2c3508cab096e043c2bf8c6919c6115c34b8b971462315c29384ff0d0201d40358a0d141228146fe8031141a28c41b683f1086e2cb408880070ada0ed2018cbe111da0a6415a814d045613a40d68859026a1b6c400824500da0ef404583e10e6a165452482e10e8a00c42b6836d0b3a1b92018ce3f162239a43988e651caa39145228ddb1b8e00c46de4075947e28f4232854d08ba0eac11181c480631efc110402b945a024451b8a2f086e2f8c51f8015112e0db41f88dd300261e4451988231ce235fc6518bcb0d4232ac25b810f0afe31a467188430d2e2e5c5188c570a4e13fc30a868100560ad40a6807513be01f45188a3f0f22283c22e85a70076034c295883f059a00c203ece3f00d6283430f8dfd06c22a040af80e101be36f4488840906ce13c439e86910b1a1e3c16c830d0c26239c6b58d951ae636245c48dc70e76376c52480e30a26142c4c1827f083a05c203aca3f0f2228f4232845d007614ac018883e80d71e4451f85c3045500c65068b9a802b28b403f8a33013a28b451b807f0c9a24c45198a390bae00c47288dd3147e02440098791104639c46bf8ca317961a8465584b7021e15fc63484ff0456338c22b862303c606b40d585fd0d2e2e5c62b859b10b22d545048a050a4e1a046fe8801002a2f844768299056a05340358d7f179612dc651810f0d4215fc51f8a2d1472024451b8ce3172e28cc6558c6900fe115c62b86811262004c4118e510f2213fc11581e30c46166c5048a050d2e149c00a8be105320ad40a685d70c9a23b46fe8b551ba639c41d8859d08aa22d40b983ab0d2204d436d8245077a1cd403683e10b2a2924170840f174e29146ed8dc71b7a0b5c2ae807d01a501ae71f808b00ea1cd4244859509d60f846de8695081a0bec07487bf088e10143fb8c7d18fe084420e84350852023c03582170376292c2ab824c813b115c51840759466179c1de89a10db501b66bf8b891b1235ac6b94015947e13fc11581ab035a188c6718a331472175c6e98e71086e0f5407f807510ae0e646de8e3f055a0054235811107ee13ac34884e912ba0d9c36d849d077a3984036407f945e024401889df145a28e451b80130f2228cc411807f179612dc651810f0d42338c34b857f172e149c5168091146e28bc21b8be3006239446e98a3f00261e4451988231ce235fc6558c6909fe08ac31181ad035617f45098b610c3e283442180df0c6637f4043825f01fe2a0462b8a5d05e236f465b86f91c7e104c20486810d220fdc015850b0a2635ac15a84eb1aea1a5413f86210dfe371c08d87531cc2398c0cf849d099e24aa03fca310b3e202c387825508621fa44218a1f130222ac4278087141228141fe84d7025e0b2433988af0b420f32018ca3700fe28b40098791147e28f427a8a39012208ac0f18a0d1bfa28cc5048a05116a208c2eb845513a21b6c1de8931076216747208e511ba639c46518bcb0d4232ac25b810f0afe31a467184570d2e2e5c5188c570a4e0f9c01886811b7a2f8414c83f707fd01fe7288a33147e28b451c8091146e28f422a89d109ea22d45f18a2f0762167472080130f22208c7388ca317961a8465584b7021e15fc6348ce314261a5c5cb8a0d0a4e37f40438dbd07ee00c45188c550c3609542ec86810e2e0d4c09984eb00f7371c2dd4031947e)) (q (ReplayFast.packedGroup 6 0x24c46558be1013a042415a86970d3a046c0a68e3f147239c451f80d314822094229811d0dfa04643f88923044a1b0c385803b0e3e31fc2234139946a32e4225815d0e2235d434a803b0e76160432f8a4906ce0fcc170821481b328bc5198a37148228b406c8139146a12c408a8a308273193452087ef096228c206cca3f1466036451885170c5d03660648a2d145e290406c87af147d03665e584b7146631ac2da86e1146e00a4651857f19c62e5c5168a2f126232ac5f0809d021229044228a35089632e40ae87111aea1c2434b869d0452202c3268635019238fc0698dd31ca228e46bf81410d2a37f41f0873b06ce39c406c823b1cc2398c43f8473099e0d54344411f94821e44227845301ba1fc2064ca2d145e24c4635809d17c22f2c25b8a330b6a1b8451b8029194615fc65580d31ba639445208a3b1b7e032450686e9147e39c46fe8d7f0a2e04fc3178e3f19c6315434b8b9702121a7427583f706ce097c0b884891596197c09c40c9819228fc519845514761efc04d85b10c09032651d83cb1ba636fc5e58a33145a28bc4988a37005212dc63585b5194632ac5f0809d19c6042437086970afe2e5c34e83f70e6a38fc0648a3103f6315c1a88d750242097c15e8a3f09fe069c3a085171ce2103430786b908de2b7c08f8a33146e00a451d840d0d720d5c1e58dd31b7e2f2c25b8c6b0b6a1b846518ce30d2e15fc5cb869d07ee1cd46ba812104be0af45188a2d0c9a034c7288a410f22209423d879d102214740ed818f04f6190c0cc850913ea28e46bf82870d2a072208fccb907e60a3c3a984451b8e0c0c6ed8230819328ec1e58dd31b7e2f2c5198a2d145e24c451b8029096e31ac2da8ca319562f8404e8ce302121b8434b857f172e1a741fb87351ce228fc71f8e511482211451a8cb90af2112c0ae87111aea048412f82bd019228b45208845146a28ec1e58dbf1ba635fc34a8dc71bb6067c58882210e9e2b2c1e083411bfa1d4c0d082191ad6009c2d58b67023e39a42e28aa4811328cc0bf808906f104d632f83f280f3374c39d8dc701b208ec6ed887f171501ae6e98dc700f2376c0358a4480ff1c24090807e823735fc33440c7932e04d203fcdd306ce122408d8595088a21f41e9807f018e0a3a0a8caf702a2199a137c3fd158900d65178035146509b647c89450d4506de7348755036e2c42132ca41141a146a125ca3318d6092a0f0c3cb069105c652482e1056e05c40f040d99ba60362131c2a110ba1f1a130cbcb054628b458084de84bf374c1e5859481af035c128cbcb145a28bc5f089310da909364118567108505766358a33145a28bc498815c82130da40fd8108849707ec4244245947e11a42178813000d08fe4218a30842329041088676847729240f082e1076238fc110423187820882064c3570191088e3fe83a2816f0f4406e80b6844339141cd837f068239441e3421588e60ada0fbcca3146228cc0fd8c57179631ac3408b7b145a1c4403e8ccd199e2f8c412814b0bca0a0c0fb89b883d31d5410a402b94820a2401540b99482145405c87b1147611bc0f44217948207a64ef886682e705cc0d1827305a905de5188a3303f62f2c62b82a318d61a045be8ce306d102e621d8515017103262198a330a3e05dc29a82f3031215e42368891095a06cc02a81e90192110a05cc0b90f62037c0708a5c842b05940b18a4905c21bea02bca330542016c02b877e842729043c887fb08c50846584864a84130d7c527420182c6059439e8a4916221d3c2f785cc820336040808dc7121a16ec5248b6b0e5a1bec2e2860c83c3292417081d9974e103a0ebc2e1012d073e219886081f72f8c517883d05f9008e5c781f1004603ec5b881d083931d146e38341033e13920e2cd89171e194a0ddc785100a19341d687cc836f0f2c1a4419f9ba60f2c443419d97961a8451685dd16fa2fe45fb89e90d9e10720b8c3b11c7d02de51b878d016d05be3aa88a282cb0f2c486416387961cda0afc16d0d3103161288395018a0e4209bca2f1296210208fc019023d04ae6518c55196e1b5451a8a3110560d4208fca3500421f945478b62800b1c4408f8005025504562bc859d031228fc0768137022905765e58be1013a22f2088ca35089632e46518bcb145a2f8458086d5106204420a8cdd31ae61bfc0f88d8909122e242ca887d0b1d0536516864d10162be20a0ca2d12660504327411199462e24222802301f604420a0ca2d146e19343cd88710d59034e51e80d308aa28fa069c0d3040628f209fc20308aa28fa09cc3510d29026e51d82d7013504de08c80b304361f2a01dcd750d2a00ea09ac65d07e501ce450879b0ca201ca08fcca3146a32e4225811e81f32f2c07c4133813e0aaa097c4590efd04962a1879481f304244f480f8802328bc31985790a86004207ccca3179631541518cab14621c5c09280f9090d04ae62a8bcb145a0a7c0db412599462f2c62a82a3195628c4516810904121c5a08fc6070e21047632688250c49046631186fc802328bc15080b5002209b421e40a7946a029c0c74115947e16c40764113946e1fbc3ce8791104a1ee40e7411189b2250a084cca318aa0a8c6558a3103fa0ae4568893f19461c5c5688817090d041e51d83570aba1d34118818e82031b8c2d940f583b232ac5e58a2d19822b4437185fb036d) (ReplayFast.packedGroup 6 0x28b430b87830f0a00a44028dfd18d21a84146820f172e149c1fb8019146231542cf861b01321bcc3408d6b03a20c24440804508460ff4540836b009901166de8045033621fc3a4815112ee38fa026ca3501c2150c1934019886e13fc11581ad035617f42998856800310dc51b8a2d0f2200bc0038875146210c43f480010032223c126402f946e1e444118a2d0f0620140168a3108620264387884f130209ba016c4ff04561c740d681ab0cb60e6200bc021086e004400680511ce2338c51b8dbd1ba639445208bcb096e28b428a8761037a38fc63486a1002e28dc0de87610a2a10dc52089df145a208c3c8806700be28c42cf824d0862202c387808f06e2257c42789810d8a239c1fe8157142d005e51a828d041e15e405a89ad172e005c432836f00c628c462a859f0c36115c34081d10d3a0fdc0168a370e1e202c22b89ad016a15e4506885304b20fe4077821f045e2ca403b827d04e210f2016cdfd009a14540318a310e1e28b4405859f146a033c11381bd05e610dc4ef86170f0a1bcc1848881005e00b4117829d13020ff41c6842d157e0114096841307ae050c12b850c805b28d42bc8269005a09f2026cca3128635d40908367009a2dac03a406b946e1c3c4058a410c8e18dc07586550f1100be28a847d045621dc52e89550c66010c0174067948228dc3c888a70cb2283441f842a80bf13fc3d8822b08da11ac2fe8a888097060c0034021802228b45208a2f08ae28c427f8a37009600445168a41145e115c5188021146a13fc28a857309c611b423581ad05e610cc4484021945e28dc0068011148228b43c8845300421e0c4538a0d01a61d9402f4021948200445168e71146e1e445e584b7145e115c62b82a30dc228c413081ff0016338c5cb82c5160213fc4988be100a236f47288dfd045621d438e81ad035617f4634867b1946001c01082f30ec210cc2b981cf0d3a38fc2358a5d07ee22440338cb71402035c7308d7500fd019651886f303d618ac492892880a300445208a2d00ca28dc07e8051081a0d5c2018ad5000e060c5288089146101960088a41145a28bc0328a3d01a613d422a8a37100a1934413822280cb28b451780111482019422b8a3100f22904008800d145a115c5188a37141a01ac51a8091146204c42bc84ff104e28b432687bf05e614542198247157202b405987f5028e1fdc0bc84ed006e0b940e581810bc1024643a800680f3299c43a800680d728dc3268a4108a61e4405b4065945e00445208a2d146e115c48c8a310e3a014e27f822a801b28ec520800d00a603f451b405380a600340088a41145a01940038183146e1e444118a3f14261c3c51884ff0e8228ec5168437081a0d5c35c840315ba14f4290818e80cb003451d8011148228b451b8ad50f06040c1e24053801a28ec520805301fa28da029ca3b001a00445208a37147e014647f8a3510461e4422082f3145a1efc28a8a130e1e1c6c38c871d146213fc50d847908da019432c83770a7a20d455c80b1015629740298693067500360088a41145a28bc51b800d147e115c51884ff009721d411580070e3a2462006c011145a290451784571462012c51d8a35147e04c428a87bf05e610cc448800d00c5012e0088a2d148228bc22b8a31147628dc3748a3f0c9a23c427f822a806b01446e34021994628b4517893117c22f2c14c80f880371d8c2e0838e802329045198a37019200445068a3f0a2e00640d981b110ae0924178846b0d4e2a0418b8690802328cc0448a3118d62f2c5198a37019200a40c1804b01a62904516808918aa1a0425b85b50dc2328c2bf8791147e338c5cb86971ce203746e98e511016047c0078be31afe149c07c811b01b237f400880871b7a13ac1b3801b179612dc5198c6b0b6a1b8451b8029194615fc06980c91482060c3c8804b145a28fc6718b97001e1a5c293811f17c6022462a868101f2046c6e98d7f101603640438dbd09d60d9c0088dfd1ce23944010887d13d202ac2ca823b148a376c6e38695025615e40c482a1070e14d4092401b803638fc07686c10ac6062c20d401b8e7a374c55287450682068410c85ab1cd22c4452480910791006651f85170456171c21c846b10ae18cc55e831b071900465168a33146e00a406980c9030629043c8804b147e202c06c8dfd179612dc63585b50dc2328c2bf8ce3172e003c34b8527023e2f8c0448c550d0203e408d8d7f056a39c46e98e510032006c30080fb1aea1a5439d858106ce00445198a2d081a0d5c3df84010faa26cc01a40119b7a08ec03c806b1c7e32dc2ce816b070e004206cc0dd1482229c40c83ed046e1edc1084089947e145c317404b948228dc0648a3b01fa036451981830f2228b421b840d06ae2b7435c8a3f0a2e10043ea87bf022626cc01a818f011211b417740359466012c01a881d0c65044e5188a330b921d040c740fd941a021a06cca37019229045198183104a28b43268a3b0f2210dc206835715ba1ae44228a13146206a43d4811302da063c02587c5083e141c281811701f903265e584b7146631ac2da86e1146e00a4651857f1956034c6e98e51148228b45178be1013a24c406480d9141a28fc73881bd1bfa145c6bf813f0c5e38fc5188c5519c61a5c5cb81090d3a046c15a8139179612dc2da86e10052328c2bf8ce3172e06f46bf8a2d145e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c51c8d7f13a231a435088b50dc2002c00d808f002228f451f8455006a09e429580fe803728c462a861b0d0235ac04682bf03fe2e5c29383f7003628ec4f28617114220143c2882304aa176420883fd0639006e51a8cb903a207c46b9804d0b7500460328a41010e28ec4f28a2d0c2e00044508a3f146e20143c2870d002211544e8801b002228fc0478279006a115429580fe803728c42cf86f300d60a045028a09008500460438001145a35ac51b8a410f0a201451f808f00ca014c5f18a3b0c2e22846de8ce31ce200d47288bcb096e38fc00d8a3118ae21d427f82a318d208ac37086810e3a06ac0d6800b033a0afc0ff8b970dd60fdc008846f12be25842b982cf054a35fc5028a090eda18e457b8cb91036008c660863f00a2398c30e896712722b12028cd7f1ae636242f98a4111420e6402880df0c6623cc2c584828023021c6de8ce3000228b46b58bcb096e006c62b82a30dc2002c15f8a3714821e144028a3f011e01940298be3146221d46348681033a07fc5cb86eb07ee13fc11581ad03561c7471f8a3b114217cc6fe8e71006a394452d868f11d228145048cb913de330431f81f11ae61cdc39e8011147e145402f4011947235fc6c480511cc2398c3be865f10fe133c09e83550de22e2400883f480a328e46fe83990b7626046e3881b0d35006e0438a2d0002290451d88a113ca1c340328617146e20143c2870f0de601ac1408a051412024451b8a41145a00040438a3b11422794032878500d62824502870f0e1a28fc30b84ff045606fc02888f511de0264237895f12c20a94421881b0776266c00d82e3063216fc1ee8789092201ca04cca37148228b40008087147622844f28785147e13fc30b822b037e014446f88e88123167c021c043115e1f7404840439476185c40280d512a6129c4cd80430fae0142040ca350a8605e44e480af0316099c12b40659466011c51e8a41146e1e145168805010e28ec4f28617147e28cc43a8a310de60c2400088a10e1a145c01a8065146621d45188a3f0a2e28dc0008a41145a188c0f587150132171c235802b032a05e41c38a3480cb0204237895f12c218ac03282a501aa042c10681450321020651886f31466145c52087850d1e23a451a80db0af60e1c0c4821b14ba226431581690101021e04780870069024651d830f0259023e51f8a2d146e29043c28001141a0cb451f8783095628cc28b81ea811328fc28b862e806b28b451b8a2f100a29043c28053006a28f409f8a32808f28fc22a8202806b022451a8a2d145e290400083ad146e20143c289e1147e023c0298a33015628b451780891482000451b808f147e27841d688050f0a28cc28b862f14621bcc09f80350c2e0c2404c888b146628d43df8879008e1bdc58e4047824628ca01aca37145e023c5208a33145a00041d68089147e145c3178a310122011c09f8bcb12622f8400684b7114a338c5cb8a3518d632e405d8c55031210346df8035145e023c5334035947235fc27580ad000228bc4a78bcb145a24c45f0800d096e02244528b97041e1a741fb8e3f146e28fc0478dfd1ce232e451a864d1ca229043f38623044a12fc42086c3124605543598149006902b6445857906ae08d41d984048157145c3178a3b1462185c3798309027e02644458535163a24b42a1821b013e0ecc1d781b3098e0fea029ca3f145a1934413884310b21c740298a30813328fc31187f1044a1b0c3854047948225240234091945a28bc0448a41000228dc0478a33146a28fc28b862f1462062420683ad06e222dc20287f1111615e41d98234811f000451b8a3f14821e1451688b3141a099459081bb03c624045194089945a28dc517864d14821e140008825147e02245168001145e28dc51f8825148227dc1d6864d100a1e144f0807f0c7207043f88a331462145c3174089947a1d8427a8a3907421064519407f948222dc4af840a80f3053c1f9401b902a006a03bca3b0c2e090c2b2831c80eb071c2db406985a20f6a022ca2f0bae253c7308e6310fe011451785d7129e398473187330efa21fc5b589970abe20841f1861d127222541364067994628cc5e584b718d616d46558be1013a0422031ca330a46261431d85ae802f00042f98e51179628b45178be104a224c41168711090e2d9c6e4890d0eae005a028c31f0d5101366c48dc717121dbc222404b9aea0712022c9970b4900ee1658208805b06dc2d54021946a06241088579018200e200ccdbf1476080427d87551cc2031c7314001800228fa00bca45047500467308e6310fe01a2006c1af0d4100066718a3700a236f400680111ba639445208bcb096e28b40108001147a390406983b108aa1e0c3c28029100a37f463486a113a221645f18e710ec235fc00b8001147a28b4008800d1482034c010878308aa28dc4e887611afe39c43c2880510b22f8c5e584b700521a84370800b18d237f44f2861709ea0ec47208ce300a236f47288823005a26045188c5504b60ff430d80d10d02244c0a98d6b16fa124c2d482bf03fe12f413a8b970d3a0fdc0a84017946a32e4146820f00322e5c5188c550a4e186c34083f703a213ac15a803b06ce154c24486d30c02180a000c011001a01440108a41002e00040258a41002200340288021002e000451a85791afe39c44ef8ce3146e36f47288bcb096e) (ReplayFast.packedGroup 6 0x2f2c41e8c5503fa05745d687110d2a0fcc6e485c5000e12dc2da8cab021e15fc15880f1058a149c08d8d75056a16040b18165148206247388d6b0eae17ac0ad82e10006188c00d803f066238fc11083cb0781000e5f08bcb0016328c5168a2f1262007c62a81fd000228dc0698a31004628d42258cb902ba2eb467187111aea002400384b718d616d4655810f0afe0ac46bf82b50d2a160441e83f31b92059407882c50a4e046c0b185c51472145c0c48e711ad61d5c0ad82e10006253c3268e510ea203b41178e3f10822c44491840e804339c401b8e71145a28dc517864d1462290431a8ce3001600040698023146a112c65c880b18aa002451c893117c2001c2068ca31ca22f2c459802701e600b401a8dbf02ca1d5401d8001148222cc51a81890a2e002c0698a37145a06543cd80eb113a08442bc80210fd600e452e82d1017a0094192403b961e0d2c49789370076188c08c87c1105a18740f082e10e8a0d040d082190b5639a458881151c7d00ee738800b0012001c0768e3f057a28b40008a37145e002451c8a4101e622cc00580d31462008c51a880b129e1934587834b125e24dc01d8a39145a000451b8a2f0016034c4a7864d1ca208bc25f84b516d60d2420a403b80c217fc072878902f62024103885f05b207940ac838100fe15844bd8975021a18f40cd85bc806f37f401a8dc902ca08ec0b78dbf029a2dac2ed81151c7d00d66bf80791471007e0058009000e145c317400994ce290451b80090022007c5188035145e1c3c516880b10a6087c12c822f007628d42ba82ee806b00245168a41003e115c518401f8012004451a803b026200d402d801e806b28bc0048011001628dc51a8827145a19342068035006e087c1598293120a094a01bc035146e0024516864d0bc5007e3fb801e806b28dc00484ff0e3a08aa016cdc71b9236fc0a08a20803f016c59a401b8542222c51740118016034c51b800114820fa451640098a2a00ec206800b146e29045168a3300120b5c22a84f5002228cc004845505ae145401d840d0016034c51b8001148228b43c886f50ff6006c1b888a1116e11dc51882a71426106c2d881b4802328d416f8057031205ac5178011146628b41a18741065226d4445803e802312cc008803b00ae28bc519816b09ea115428a8a2d001e26d404d888b025d004651881a302e6063c10f821b06ba098c0974009946600ec51b8a411c7e00d410f87910f361e6451a8057002228c462a800f1ce2002401b801f100e290451b80350f2228d40088a311466003c01b8048803f002c6518a33179612dc63585b51956043c2bf82b101e20b1465c8cc1146a112c0ae8bad0d3a36fc1fb8a2d146e28bc32680d300023944520822f1116338c3f8871112be35d4384880d02c6011c6e38165057a013400f8aa50bb61d146fe8341026e0684021802d0431013651a8049881a241448740479ad6071a021cd6b01a6328c05f8a210466052201bca330686013c2198442801339c40058ca314662f2c25b8c6b0b6a32ac087857f148228dc71f80350f220ac407882c51972330451a844b0076015c0ae8bad0d3a0044518800f1b7e0fdc516880b18aa28bc4988be103121e643cd821f0a2a034c0008e5106e222cc45b83851bfa1fc434f81930d7616fc0218009003e20e455284db1aea1c24406804d04b9002628a8a33146a0624021803b081a00242d886b9014d002628a8a33146a062402181ed040a082c004846d02ea0582004ca33146a0624004803b081a1dfc01b8095014e156c031404394660d0c02781e7007e012201bca33146a062401d840d0efe0be404a84e7014d00465168a370076002c5208e3f006a1e4451a8057145e193451981890012087c28a840d000213fc07481a702620b9c32280110af22e744d380428023002c6518a33179612dc63585b51956043c2bf8a41146e00d43c882b11972330451a844b0076015c0ae8bad013a338c0fd89431aea1c2407882c50d3a08a41738131034e03a40c48009043e10346df880d002239c40008e51148222cc6fe804d1b8e2414028401180ca145451981a70c8a03a45168a37007629043c88a3500ae28bc32681890012087c000829b0022057c2f484c9092e126402c8046802328cc5208a370f2228d414d800b007614540d3864505ce04c407481890012087c20680d3006e15a429884a5092e0cfc2b080110d0605e40c7805505a2059c1854037948228dc3c88a35026213fc0c48515081a01a419e82e905a212b419480cd006e014a034ca410f2228d4482818e80cb05f40f6877f03f207d404a8363014e018e1cb82e900d1011e19f80470b05014e17c872080a32a942ed404d9ad6071a021c4b3008623340af84c900c6126419f8047929e0cda021ca35031e1a0c0ee838b0aae038c0bc40358076002c0698a370002290400d8a31006a28dc519800f145a202c00580d3000214640118a3504c628d401d8a330312109c02a85430a2a1d44206847d0b8e240452e82f908c202542b0839105a2029c2598085049d00d6517843b00ae28d437a87fb116e14bc50a402394821bd43fd88b70a5900462b0837b0021006e2468a328023025410d80c4801728b451b880514821e140008e51179612dc51f8e71011e37f46718087147636f42f9806500a62f8c0088a3d1c820ec43b0845509ea)) (q (ReplayFast.packedGroup 6 0x112c00c815d175a191c3cc8a2f14721e6c6b58d731b1228b43278dfd043e2c342f98dbd021e172c15880f1058a1a741fb84eb0e6e39c462a8189027601bc26982770b1e2e2467180168033290400580d3000628ec4ef8001146e22844618011030628ca008c001145a28dc0088a2f0c9a209c1b28a41000628ec450800b01a6277c00c895f003a002c00c846f147e13fc0508573000d0076518880b0e1e006c36e4019948200445168a2f003a28dc520800b01a6000c51d89df000222843318011145a28bc00c894f11d60e7a00cc001000628ec2f98dbd1482002c06989df146e22844618bcb096e328c08785cb00222f845168a2f1262003465582b101e20b1465c8cc1146a112c6718ad10d3a0fdc22b8c5716020c446ba81210e6e191c10f8b0d1ce219344138e51122e371c4868019018631a200ec457146100666de8bcb17c228b45178931001a32ac6608ad1122e371c51c83451b020d945208a3b1142277c38685f31ad628843aa834905c2025c6fe8933026e020c39385ed03b1004600580d3145a29040008003147622844ef870d146e0044518859f10161c3c00c895f12c20a9400d817b07521444106864b11ba0644473896b00b900660018dbd00162f2c6518a4101a628ec4ef8001146e2284461801106fa32ac6b58cb9198228d42258647161a087c3f080191b8e00745188a3f1476002c6518a371796003c02080711ae6071c6718710803b35fc00388370b1e2e246718b808033000c51d8a410002228400580d313be191c00f8a2d000628ec5208001114228dc3cc80190f3600746fe8dbd00162f2c25b8ca3021e034c4ef88c30b9603c4008837d19560ac41628a310e1a35ac37583f70c3631547388a3f146a112c65c85f31ca2003c634807103e21cdc4868a4905c2025c3aa87611c7e338c22b85bb17c621fc045401f8be2001a00dca3114761aec2df875f06320ccc4734019800636f40058bcb096e328c0878a4101a628ec4ef8001146e228446185cb01e200441be8cab05620b145168a310e1e1c344058d6b0dd60fdc65c8cc10b3e28fc7388a35089617cc7288a391b02070c0cb83450876003c57b8b6b00822e3c5d685b31b8e00644af8961054a1aac5168a4112c2257c1528a310e1e202c3cd83a90d7616fc3af889300da38fc6fe85ba803328c43878a2d101628d45208a3b13be191c586821f0f320dd40cc8a2b115e0a944a98673109e19e426b4011947e002c52080d3000628ec4ef8001146e22844618a35089632e4516870d19462f2c00881c3032e12cc5b88019147e004451c84ff08de15ca00cc6470cc62c3410f80db0fc201c400c89170002000c51d8dbd0016290406989df146e22844618a35147e087c0e18197096627246e38d81000636f40058bcb096e328c0878a4101a628ec4ef8001146e228446185cb19c62e5c51a844b197228fc10f81c3032e12cc06d8071056a28e44a085f3121a03c4162872f07ee1cdc5108a39147e13fc2f9875506920b8451f85151ce239443488761093638fc7308414803331a452080010016034c51d89df1142198c4f789f319c628dc4618a35089632e4516870d19462f2c388894300660062008c00b147e004423780a109fe15cc00340118016290406980031476277c0008a37114228b43238663043e1e643cd801d0021006600380d319462f2c5168031073a08f44f485a9027a063c4c686ef13360b7c2c940118002000c51d800b1482034c4ef8a371142230c51f8a350022001c28a805e8023062415081a505da028a004c0891465000e51f800b0012001c0018a310a2e18ba001c0090016001c0018011030628b4520800308ae28ba001c00b0012001c0018019070e016c00f80030032002c004800701a628dc0008a2d0036060a00fc1b9146100165e58c550d0232e46518004803729043c886f50ff622dc3f8841b0f6a284a00cc0090016001c5e584b718d616d4651810f19c61a5c2bf8b970a4e006c5f180031afe10340698a37000239445208a35196e1bd438388a11ce237f46df83f70032002c0008a41146e034c51a86f5081a0dc445b8a2d0806084a00cca3118ae1d040bb81fb0b9213ac03e81d30d2a371c08386b91c7e044c4f480188037000c5e584b70016328c0878009000e31ac2da857f1afe28e46718697172e149c00d838700b6007c00180090016001c0008a3701a628b40118182803f06e4518401b979612dc0058ca3021e31ac2da857f19c62e5c5168a371956145c06980011ca2290451a8cb713ee1e4437a87070296008c3188cc108be078c4508e711bfa116c5188c570e8207dc6df84ff0b92092c5b98b6b07ee024c1aa8bad1c7e0ad402540038016328c0048007179612dc63585b51956043c2bf8d7f01e2034c51b80011ca229045168a2f17c224c400f8a3118aa008c0fe8a3519720ac4225815d058a149c5d6811b056a338c3888d750d2a16040b180210016328c0048007179612dc63585b51956043c2bf8a2d000228dc0698a2f003e28c401182b101e20b142938be1126231540fe8a35089632e40ae8bad0236338c3888d751afe0ad434a858102c619345208635101628e441e85c507e637240b28e711ad61d5c0018dbf0be605041a48dfd03ad000e5168a2f1262002c0008a3701a6007c5188023146a112c5f08ca318d6338c0048d7f1972) (ReplayFast.packedGroup 6 0x202c0d986230a2e1bb423480030ada0c0444b81d50fa628340528a810d220c5c3dd4003946e000451a8003001200040018a3f145a201444b8a35043a00a451984690ade19241b6886f13a20bc400283a28013060c003836d1359001659480128007060c51a8003043a0002001ca3f000600042348a2d1476001c4028a350ade0f0c183800f000228fc2348a350ade28b40018a391476001c18383c3000a28c430b88050de6002c51d83c30e1a28c43798a330b3e1c3c30b88051266195c2688b150a7201dc004884f115e266c4ce849f0f020eec3d181430d95002e0088a3514760f0c516870d146228cc2cf8617100a1e14005893b024e1e1451d83c3146628c4387818b030e0cac0c98781109e22e447a8319115e090c006825680230c243d189c903160044211836d150100465198a310e1e28ec30b88050d4a01dc096899b133a0eec12b400f947a169c007800108d228d43c28304801f003c211893306da2a02007ca3d09ea00042348a2d1476185c51a856f050a124c25089c9061204a42a6818c801b266c1dd400b945a28ec30b84d701ce2a2a002c001146a08740008a3f08d228d42b78a2d000628e451d8007060e0f0c27f8617146627443d8852b04562b840d683470a8a1e0c54084170a72054c142878f115e28cc12089c9010212a43534003800628c451d8005001e28fa002c0050ec228f2004ca3b0c320f0c5a44005800228d410e8003146628b42cf843b147628fc33084690a0218641e184071692108c499836d0809000e21780019ca228b45208001146e002c0698003141a28245028dfd147e39c40048a33027e21d471f8a3118aa0034517864d002200144fb88250c6204641f28901042e36fc00a8a371482000c3748010802b28e40ef843f0ba635fc5168a2f0c9a24c45f0880b179612dc651810f146631ac2da857f01a6290467183a300ce1a5c5cb87130d3a046c27583850d66102c6e389d70d2a11fc223400599c62f2c51b8003148228340048a3310ea31540058ca3001a2f845168a2f126207f451a844b197209445d684b718d616d4655810f0afe0ac400a8d7f056a000451c894f01e20b1434e811b03120044206864d146204fc71f8e711bfa034c72880051aea1a542c0857906ae10141d98235045e210400b8a2d126238fc5e5814d12461acc01a8dc8802f0f2c6df8dc703d204d42dd4015802228dc52086e9000500465168a37001a28bc32680091466002c0698001147606f451c801103be174c0154011801a28bc0008009146628dc5208003147606f451c8d7f141a21d40058dbd179631546518be1145a24c40fe84b7021e31ac2da857f195604fc71f8e711bfa03c47288a3519720ac42258251058a149c5d683f709d6338c51d85f30e6e1cf451a844b197236f462a80d319462f2c00286951b8e24342dd8a4910fe1bec3148754801b28dc0018a4101fa28b451b8a41147e002451988751462202c28b800b01a6000451d89df11421c3400689f70056085c144807f0caa16fc38a846f0cd609ac1ef81cd12c606444b780f6801b00240c18a32801328dc5208003001228b4517864d104e2bec008800b146e2904001800d10ea1ba40034011908628c2006ca2d146e0024517864d148228fc00580d3000228ec4ef88a10e1a0034423802b042e28e42e8846f0a2a152c13580a8801b28b45208009145e28dc326882700062bec0088bcb096e002c651810f00122f845168a2f126200342bf80f119560ac41628cb9198228d42258a410002034c6de8a370c9a209c1b28003141a39c46fe8a051412394443a8ce318d2001c00a8ad1013a1d84388869d1c7e35d41fb81211ad628ec2f987370e7a36f40e381011b8e01142dd4011908628c2004ca371482000c07e8a370012338c516864d17c6040c32a8a41179612dc0058ca301e2043c0698001147636f44ef88a100561c3451a8cb90b9600442258b9718aa167c6b582c50dd603d41fb81f11ae6005c0008a3b0be629044508dbd146e000c5068e711bfa002c0698ca31ca22f2c516843b0ec206f45a88e3f0082020c3888074802f060c0034009946e290400180fd146e29040018a0d0016034c0008a2d1476277c450801710ce00ac38d8009147e034c43a80b9000d005e00580171b7a002c5e584b71946043c2e580f1145a000451b80d3148228ec0088d6b0e520df465582b10dd60fdc65c8cc10b3e28c451a844b000639c45068dfd140a282457d8e510ec206f471f8041175a07c46b98a3b0be629044508dbd19c6210c388881b038e371c2dd80831272187200bc183000d00460058a41146e000c5068a3f10ea001c28a805e801328c42cf880b0035000e0018a410016034c51d89df000228dc45088c3002228cc00c8009145e28b43268a3f002e0074520895f08de28bc5188a33146a087c3cd87f1111604ca00ec7d50841005e520800b01a6000c51d89df000228dc45088c3179612dc651810f0b9600445198c6b0b6a32ac1588dbd1972330451a844b003205745d68009146228fc00784eb147239c407882c50d3a0fdc5168a2f1262315438685f31ca2191c3cc879b0c9e37f46b58d73002e08bc08c82db19c603b443f81111c7e01ea00bc003147628dc0088a33001228c451f800f1afe290400580d313be000445088c31972328c5e584b718d616d46558cc1146a))) (q (q (ReplayFast.packedGroup 3 0x240038783146500260008003147e0d840028a2d007a069c3118a31146e28343f94005800600141e78a34800b28dc0018001147e0d840028009145a202c411870f08d208e410f81f2801328dc0048a31000210bc0038005000628fc1b08469145a27442d14009947e145c002800100060d842348a2d001228fc28b800108d22472004ca3108721bb40d98623146e0bdc4118659019500165198a3f0a2e000423484390dda06cc3b54003946e000c0028a33000228fc2348a2d112e00245168001112e000c0028a33104628fc51d886f0f2200bc122823e8013034c40289d10ed900165168a3f000200f451b81a71462) (ReplayFast.packedGroup 2 0x28fc004800108d2000c5178a2d146e20943c8800b14620c8c51980050489002e2128a36801321bc51f4005800628bc5168a3713a219ea001c005000228fc51a81050005001600080030012002c0028a2d146e1e445068a3f08d207bc0c28a131462208c14a8a32801710ec3574009800200140018361145a)) (q (ReplayFast.packedGroup 1 0x28fc2348003145e28b422b800b146608bc04f86d6800f000451f8323000e28fc0008323146613fc2348003145e28b451b87f91231001e2178006800b) (ReplayFast.packedGroup 0 0x110de28fa000c001000a28d410e80071462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000000000000000000004000080088024000420000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000000000000000000004000080088024000420000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000000000000000000004000080088024000420000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 58, 74, 77, 87, 91, 103, 122, 204, 230, 234] 0x44000001000000000000000000004000080088024000420000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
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
