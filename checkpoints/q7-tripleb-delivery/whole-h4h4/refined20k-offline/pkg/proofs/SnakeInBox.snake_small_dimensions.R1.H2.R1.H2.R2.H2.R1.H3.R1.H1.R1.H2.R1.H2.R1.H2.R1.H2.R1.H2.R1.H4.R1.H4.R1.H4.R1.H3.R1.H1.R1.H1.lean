import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023e440879)) (.fork (leaf 0x15e29c4782f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10f195) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613425843) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1be35c678c7)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e859) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x5b036)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846f8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a31461845)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e470881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xce19431823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec578ab)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1141d9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c45788f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21b43284d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1101a1) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c658c3)) (.fork (leaf 0xee19c31847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc48831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1ca19422825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431823) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043c841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1a433863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c62cc51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb8d6a236)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c31847) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61bc3582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c668cb)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842c851) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a433849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023846e8d1)) (.fork (leaf 0x19a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xea19431845) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda19426845)) (.fork (leaf 0x1da2f45688d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61ac2582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1da3ac728e3)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1762b45582b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1161f7)) (.fork (leaf 0x17a2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2022043e841) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb7d68236)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10e1ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c4568a5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c32863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x12781e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x79072)) (.fork (leaf 0x1c22844e821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2781f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1131a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xf21a433865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x114197) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32835) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4f01e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619431823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61b43584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da39471865)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb9d6c236)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da39462865)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c668cb)) (.fork (leaf 0xee1bc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631461883)) (.fork (leaf 0xd619c31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x115195) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1a233c668cb)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c428831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22644b889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43582d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba15426845)) (.fork (leaf 0x1da2c45682d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c460881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043f841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1de3ac578ab)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1622bc4782f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x10e1d1)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc778df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6785f)) (.fork (leaf 0x13224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1de3ac678cb)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc568ab)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1131c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2c45788f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43584d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x73066)) (.fork (leaf 0x1822844e821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13a2344580d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a433865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x110197) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x87)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d1df)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb155b2b4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431843) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb956b236)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1da3ac668cb)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10218428821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0x123896))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432835) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x6704e)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x134838))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b44682d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728e3)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c861) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5588f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b826))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629c51883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb8569236)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xce19431843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12789e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac568ab)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c45782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842f85d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c32849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4778b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x116a2b)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb255d2b8)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61b43582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xba56d236)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129e1608252894b2b842c180af0425122e08d811d04b512262c28542890b150c240c35506a6094a10ecae1043a2cfc10c446791a22b9a0fdcae9123e07ec4914463868a0d04129434986920d1c129433391ea0cca20ec40f083a117647a898e88af0c3c18a825a88ab3e647d442db85b637ea228c2db1bf1109e16d8df6884b0b6c6fa442385b637ca142c2851a2110861428d0e883f0a146864419850a342a206c2851a110a361468d0288130a346804401851a33fa1ffc28d19f90fee1468cfa85430a8467243f98542338a1f9c2a119c10f8e1508cde87bf0a8466e43cf801633521e1c2af18fd0eee1578c7c87130abc63d4383855e31e21c0c17718b90aa61548c4c86ff0aa462542ab855630fa159c2ab18790a3e61782b3051e30821bec2b318390dee56d886886f32b6c38c437793162f244c74365935a272c4c7436395ba02d420a810c86bf2434199c9c113110c961a7825286432b9c28582f3853a0c02177c2610c6a240c31742dd82222b7216dcdef000237c2165cadd15ce016c184806d022100ce56e810d0066044a049c09301110ac64fb89f904ad0ab657282e500d20bb2153cadf0ec22e1c3af42a598aa315c050c63d01422ba205cc65701722b82150ccd904c6336a146ccf719f2059638b8ae102ca2baa145cce7166e33a2142cd0504ce341a13dc67f15c5040e6628cc3165e3262080ccad020232ba005c00b197e32b4657817900160a8c1578cbf020631bc63f8c9100160abc0bb8cbf020633046528ca71932323463e82cb18d905e66418b2d1909040e6578cad18ca2c8c633400b85b6040c1578c81054631cc1568c630552314c0bc828505160a34150827b00163e9c7d28be28017002c5f8427b84f62ffa150c2a518110a361508c1685170a346134285850a30da0bcc2a71889040e15782a302ee0aa41558c95192e320c6428c7f18de31c46328c6718be313461f8103051e0a2c60f8c211836303c0bc8c0c820730bc6148c2b02060ac216dc2af054605dc6548cab19320b1c6488c7f18e20b2e62e8c551636315a163cc9919062ca464242b38566302c12f8c0c85670a2c60742b18d962b72157cc7504ca31da151c177055a31820bbc2af05620a8c147828b186230cc6158c1f1842306c607817718190ac61558c40855f0aa462742ad855a0aac1538c42855b0aa462842ab9872000c61d42a9988e098462442a7850a0a8c61a4285851a0a14612428d85420a3460a42a1854a0a8460342a5854a0a9c7d28fa317c10a9e0058bee854b09ec5fe42a3850a0a3c6114285851a0a14609428d85420a3460242a185420a8c7d18fa117bd0a8e0058bec854309ec5fd428f850a0a2c6084285851a0a14601428d851a0a3c7d08f9f17b90a3e0058bea851b09ec5fc428b850a3004145828d1f3a3e6c5ec428d80162f9a145c27b17e90a16142828b1f3e3e745ed428b80162fa2142cbf704f72b645f9400b95aa2f92004c009170a002a138c0091706002a137c0091702002a135c00916fe002a134c00916e6002a003c00916a2002a002c0051612001a133c005160e001a132c005160a001a001c0051606001a000c0011602000a131c00115fe000a130c00115fa000a12fc00115f6000a12ecadb15ae2bd212dcad915aa2bca12bcad715b62bc2129cad515b22bba127cacb0015090e563800a84832ae40054231956e002a117ca63001508b652f800a84532794005421193c2002a0fdc875000d07b6439800683c721c400341e190de001a0ebc8490005074e4238002838f210c00141bd8e42001a0dcc71f000d06d637a8002835f19a400341ad8cca001a0d5c663000d06a63308006834f18ac00141a58c4e000a0d1c623000d064e30f800683231864003418d8c2e001a0c5c615000d06262ef80028307176c00141798bb2000a0bbc5d7000505d600385d5000905ce00385d3000905c600185c9000105be00185c7000105b600185c5000105ae00185c3000105a600185c10001059e00185bf0001057e00485bd0015057600485bb0015056600485b50015055e00485b30015054e2d78008828316b4004413b8b32002209cc597001104de2c98008826b148c00441338a420022098c51d001104be210800882530acc002410b85620012083c2af00090416156800481f30aac00240f78552001207ac2a7000903ce152800481e30a8c00240eb85420012074c26b0001039e132800081cb098c00440e382f20012070c177000903360ba8004819705cc00240c982e20012063c16f000903160b68004818705ac00240c182d2001205fc167000902f609d8000817704e400040a7826e0002052c1330001023e0668004810f032c002408581920012041c0c700090206062800480ff030c002407b8182001203cc0bf000901de05e800480eb02ec002407381020002038c07f000101be03d800480db01e4002406b80ee0012034c0750009018e039800480b301c4002405780de001202ac06d000900ce0358004806301a4002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x320c6628cc318ca319c07e86c515b9040663f8c6d18fa324c652810119750e061c08c8d079e040c65043bb879e040c1dd8ca5197a002c66b46eb8d9a347a145cd331a621bac690828b1a451bae1548cf1081210841fcc6cd1a390aa61fc86eb071232f415483bb194d1bae6698389196e32b46578cd1198a2cc466143898552328c65082c705570a3c64442a9851e0e04647428f87121bac37682a905561b8c14746ed854a316a375c6c318d51b8e3718add1856184461446e39852019c61540079bc2001c6f146db9c36001470e46d99c52225c71546d58daa2b74772841b1dc51b5677180371dc915b679e84fb1e7d157e2b68f690abe3d9a2b6c56d15d91b3e7c482711f150f0e7c880091f250eee1c08c9307861b0c1518c6e87030eec36782a507011b3e3618c6c8d9b344c571874b1a291b2e7078aeb053e3832364c09b13422ba2109c21315c11b1e21580ca8d87319405b8c668d83330c66286e90dce097235bcae5110a269c2f488a88d6b0974132825a8d6710dc13c84768d5f0a5c167826c8d5717bc3b146a590aa22c2351c001057e09dc13646a194562f2c512469d8cde179c2f04697921218cc317469593be21b2349c78f0372068c12e467f95d219fc5e789248cff247457441b98f1606e43c7466d866a0cb412d461795c2162c30b8ae10c2a19ae056825a8c2f2b840ad86168cd33acc75a85b912d62ba21bcc78b0f1e05940dc83788ccf2bb453b8bcf14f90c961a583248ccb023c04181f28cc728945d98a2c8a931524576466195ba1a2c41a86d28cbf2b9c22b825b00b6147a32ec38b01e60e4232dc29d091919664f689ef04ad195e3ae8ade8cab2b9c20a864d80c20c02325c73515c519164048ae289c32b9410f8221044a096c19484e115ed190e0e681cf04a51906412824915bd18fe078825a8c7b2c740fb418195be060456f81490366067231cc221029207e231ac48b04b6011c07d462d82c2084a270cae509c20cac176462b839e0222314c88b1122095a313c4e9086e11b2312c49f0942096a226c44d0896094a311c4e309da2bda310cae7060e0c2c589803715b9187e47688ef04b904ee574885b133a240454786188273001409d8139056918765748923177e24920d4cadd0dae06a4369461b88ae0b9a30cc91f15d1185e110821a8c2b084c10c80c30c27088c12d460b88ae0c22219caeb0866288a301c1f3162e07da27dc4fb14862b922ffc14b0a6917f6250814b08e117ce250814b08e5179614e8ae68b770cec2dd45e3937a271c57c406780ce184c5734599852a0e9c1c6457b8b0a1662292c0c104b5045e48c852480732b8c3968806805700e456f857b007200ac2f18ade80572b7402c8025004e0b740158116821304244108ae28bc72b8c33e88210e4e20e440445df90fe095a2eec91710fe262a2e8cae3104217422edc6731329176633b8919131515b67b38f690ada2a5457445c98a1617222ebc821100d17564b0895d04b9174e44089f71449174657187270ce220d440445cf8ad60daa182c30515cd17366a68d628b97365c1138d988b930a741864115822a2b722e3c92715d115f6553857c834b269c0d245c58e5a170638186fa8b7f3d441358f5284df269c13745b99d660e8475a4595822e2b72088c33b0a8d02e656e8b1f022102de05b80b915b916267438e9a8aff1cac52b887b144d15de77782691de1155652b8a2e80773dcc01d4417887e150a137c8790aed06d6571867d1015069633e8879131900ae2dc80370055042657186710e4e149a01ec26f1ef900ee1378f7a806f275c20b8ae6805700e456f803b15ca29042dc802b106a2b8a015c03915be00ac39585b90172042401b85c100762b9401e825f0b12171457385550eba165420386731106264451481a503690e1e44188a880d310b4299402b8b7202e4084857f004a00ac0348aeb070e16fa0ebc54d1696150a0dac1d7036915fe2bf8ae28b831a5434d85c1171a1b6a2e2c6930d321b622e1c7331455170634a869b0db100de01c8adf00762b9401b803d0a222b8a2c4c9d70c1e16222dfcae70a160c1a2dec66d0c5d16ee2ad85468b732c8456e45b78ac207442a445b58ac21522299caed0b0614ca2d9c67d131d16be52b8a268b5b1e643ce8af889473c8c2518f248adb3d9c2b68f688b3723545c888d28b3307442a7459795ca22a45e188a684df3ddc1378f788b13162456e459595ba1dc43b685888aff2b74307857e8b27220c4c645898da62e7436a457f95ba20d433886d28afb2ab457c457b8e562b8c41088350ce220222bcc72b145d15de3398575939226322b9c78b17561e322b8c8d911b62be22abc1af04b9155656f875b17561d620dac1b504ad15465528aab15f114d62388b5708e514ce57681d10a6514464108510895312a457445338aba152a297c9190cee18ba296c90d1382264a293c8351011149648b82568a4729043958a570a4321ec513451f95ce0c245ad83048a3b220c513430986122b9a287cadf10421ccc287451b8a8e2bb2288c9a70cfa1ae2287cadf0bea29043ad4507857a0adc12940cb88da11d4065849f04b5129e16484a689d7058c24644df873e0e6c12d44db94fa2bb2269c8dd11ae0972267c42d0a9d13362c18542898726ec4e18af8897b267c4cb8af889570d641ad8252895307ec491895704b9) (ReplayFast.packedGroup 6 0x1c36c86db1c021b2c70846db8db6387a36cc6d91c590b6e6e882da8707373c1c1437f9b9a0dfa211cdc906f9001e38e8423000e371c3918dd6800f001c6f2471d9b621b8e6cd86cf9b0a1b366b786c59ac21b0e6a5869d9a6e10361ef8d2487f7332415943df8c7e1a7420683fb19d6331c1ef469d8d9a345a31fccb10b7f321c64d42a598360a9222acc1905490f0e22a83c30d9e3e3a1e1c3c31f2d115622a85bf0d9e3e322dfc3c31f2915b62df8f4f0ada3d122dfc5bf1eb111462288f4d0ada3d0a228c5bf1ead109e2138f4b0ada3d02213c5bf1ea9109621286d51dd910962bb8ef8883f107c36a8eea883f15dc77b441b88361b54773441b8aee3bca20cc41908361b2c70c441b8db6389a20cc6d91c69100620084190d96385a20cc6db1c49100636c8e3287ff0ffc20086cb1c29100636d8e2287ff1b6471843e387c60ffc3658e1287ff1b6c71043e38db238ba16dc2db07c61c8c6ef43e3800e37b21c1c45107061c8c6ee4383800e37aa1bfc42706fe1c8c6ed437f800e37a21bec42506fa1c8c6ec437d800e379a176c2ed083e035c677840085db1b3468d42b3856610641ff83e319d90ace3668d18854b0e0c36182a506fe0acc1be86e2806f00dc20d8adc84db000457282ed055a18fc13646098cb618a412b86090d3919a62ae856f0ad61b1230ac61515c112165768585090918ae13080af0c5518c67598eb50cd21c72317c2610c6218ba044c26101220222387cae3106a1c3a386caeb0b021c323e7c6a11456146457346af80021aba09ec2630862051409e46ab95be1e6c355469784c2034405780888c7b1c3c571463984c21a5a2f2c221029218f431c45bb8b762bb224bcaeb14b2295c2f284968b83098c2e047cd84c202cc04447cb84c218aa2ffc4a10bfd1f260008277085e09b2004c009159916f613085bc8a5f0984297435795da0d5c24447c787222d741c9454b872a2c841c7419b93162e944c9419995be0664599819a8a8f2bb42a58b6f0a8d02e605c81148b37166c57347c590122b8a067c265019d1f0e2a58aec8a87150c576454d8a9a2bb2246c48d15d51f063f28ae086d70dac57447bf8002212a135c26b14c916ae4658ae684e309c42d547bd90162b8a3ddc80715c51ee64928ae88f6f248457447b5800209b23d9c92315d109a613489e88f6322c457247af915e2b923d6c8d515cd1eae4678ae68f4f098c09e436986d22ba21b6c36d15d10dbe1b78ae886e70dcc574442984d210a21b8c37115d11e8e130808885cb0b9457247a184be00d2171c2e315c90ad600282b4891f123c575479d892e2baa24ac49515d5124e2498aea82f7099c0bd419f833e2b7a3ccc19915bd01f6001807c832b065456f419d833a2b7a37dc2630df5085e10b8ae0843308645704215842a2b8210dc21b15c10c0e1818ae68f1b0bb457242eb85d62b92173c2e715c91e264538ae48eb71d6c56f478791522b923c2c27115911e0e4568ae486170c2c573430186022b9a3c0ca7d15d91dfe53b8aec8ed3203457146dd94fe2bb236bca7b15d91b4e53c8aec821f043c56e410d821a2b722a2c54515d917ee130862e8b631b7456e43f38da62b721c4c6d715b90aae4048ae282f32014571404f801216c2026c04f009a2b942fd8ade81af0fcc06b8ccd0206330c6628ccf0dca32bc6598c9d0556320c13d8c8481af1da41c48caf195a05e41c48cad0ed2035c1558c9f190e0e0c36182a506fe0acc371837d18322c3460d4179993232740bc82aa81af320c06b8c848bab3acc2ea8eb48efb2b8c4038bb1101500e657188210071065e0cb8ade8ef7268433e83768ef30b3c16a82528eef037c06e82528eeb26245e2898e8ee7351c3cf8d488ee310e4129411382262b722f0c25f10fa18342f0476f94562f1c51146e38dc630b21c4c389196d157e2af8f6c8ed7157c7b54769871232e2152c2a518b11b0e3618c688ec706140c383248ec32b94024806f05cd1386111822115ca096c13f84e105d91d7e57080b504aa084a3aec8ab15c91d667a38f490a322baa3abc1f5167207e23aac85b124d1d4e0a680e303ed0c5e73183171cc91d3e6cb87ef1b311d3675989591d691d2e248841b0da31b44087473b934e17744c5888504ad071e4c581c70c311cde019825a8e6b2b9417280f705cd1cbe44b82d113151c963d481cb04ba001412d47239baa12446e947219b4a369c6cb8d991b162d3c6c1471f9cc6237c732471d92ca2be238cc7df15c10ba61748ae48e2f20d4402470f8d162012386c29d092d1c1e572870185da2c2c17446fd85062ba237cca3b0d411a9626986a504b91bde0b0883115c11bd65468a8715f11bce57382b9081e197a378c2830ad611b2377c95512a22be2266c4cd15d91bb613f849f08e11bae57080b50b16084a362ca7b11f22ba232dc72f0e6e095a248c83915c5075e0eb8aec875f0ebc4ac8ae8879f183c3088307860e2b9a1ddc7470e92095a1c0c43509ce11b2163c49115d50abe28b865a8547097c2f042a18e861cec12b428d95ca21ec51c88b0817b02f407482528517240c47f8256850b28e44f8866282ef0e741cc8af68203398c1938e6481fb26345e6898880170a2c3758285051a0aa467a82a107760e04005817705460abc66a8cc319ae320c16380fd190a33143488c5681fb31746388101190a))) (q (ReplayFast.packedGroup 6 0x24ea4dcc3171cae26d671b8e40935b39b473783171c6e1c724d4c03d0fae00ec4d647e3947228b2005c7590fc626e469a89b51352002a4dcc2ed001526d60dd8d2091cf3bec2248efc8eb3339c0a88ce888ab1d645738a571e910a9647382a50bee1152473cadf11ce0a942fc845491cf2b9422a80510549239647288e715d126ce76c83f71dad26b67c383c293530aa406b464f8d0a193c2fd415395d61234163815311a5269628584dc933f1dcc691499795d60a744c0c50b091925fe56f803f09d225f60a781968e271c4c3d28792855f0abc57548dd95ba1a1432785b08c0b0a7c14e8ae711ba1812344c25705421a224bac037138a0e52344c6890c0e0a8a4b8c2950736152a4b7c3e907b925ae14e8407072925a6342868904ad259603086e092c727ac54046e1807e1e82324cadd0dc219242d849618c7618624aecb930b8d143628684dc923f28e448f47af95ca1ebc3d885f909f6065a2dec64f0b79255e13c89508b572b9c52b860f0b5507b63ae81ed0f0d254614c87b487ef25444dc83f715c925464da8ae8929f038412d48e191c21ec24a4c31d04b525062c1854e80132aac004493f8f2e097249ecf291e56128c78a8f189277027448d42b39e323c9a147ce931d4e3aea081c28f02060aca49ace6d1267390472b492b943e1b4a0ddcd4703763522493ceb307563ad2492c58b053a0e2c5b883968b1f163c2c186d692472bac1638b5b0929248605a810c923f290427d88f715bd24766b68d749237053c0f848fd8aba153a3fccd970ff2366247bc14f08e50026529800891e7290451248ef85a60b3412948ed95ce1eac5e084668aff29042bf48e99a8e1e946a448e79bfa0a246ff458f8b1e2baa472cdfd050e37fa469c49d11a51a5634a8ab491c32e2c3d748d98c1e2b72146cae510b60a3246bc6fb04ad068e7558ebe831b068c0c687948117022c3d148d59e1a3c6c79443af875e096a469c49b15ed23466ba8d8a8c0b2b9c3028a5708cd233e3ae8bbd0f05233632885fa91672084459475f95c2162c0b1875e81b3036406d825291972b94277804b05c9232610b8b3b043123062c0858d0efd22ce393881091632b7c3cc8b35033d22be576858503ad22b63a08178915705e45d687bc91532b7c277814f1152061c0cb48a995be13bc0a78277111e065a453c5e90545226e32087bc91331cf439c8256911f0614129488b816e02d41f94693881603541ee41e18b561eac0f086928e5b1cc4396825690ef17b41514875886210bc129444993f62bb42248aea90e727ac0eb858115d51f2e1a780d90f9521c639f8a57144521be1738b5505d521b65708223015a085a428c77710a121ae42787be8d4b1a9457245918b0a16443bf48698e6628ec5174771886e1dc2378c14f09f20a0c3788b7508d5219e13a87b490cb0a6c3da45b78b6e2bb2431caed0b0a150c0ee81db04a5218613c87b4888f111c222825290bf2b7c27c814f032a2d040cb485d836606dc12d4855813a0daa428c40b07b92136572828309f20b923e5c0b301221f2a37cc7330df1212e5768a8f13d61b4a424c6830bf5211e16b82d904a5211604e8ae8908727cc4fa8256908327cc43287be907f20fc4d183f715d120fe4d48ae4850f0a1c42e8ae4907b3afc76085b91d4e3a24749483b95d2267430c483995c61c9c40c876890572b8c39e868f02f1209611e81ee900b2bac2c581610919106e77f8edb08351f8675b8ec88fa73a3c75447d19d1e3a8a391ce691cfd001e0038e528e3b38f472946d99c7a3962211c4230db11b8e6ce8db28db736746dc46cf9ae2361a366cd711b191a7634e8d628d97349c69f43df87be34e2362cd271a711b0e36187d31d211b0e1f187d11d010f8e1be87231cd50df600386db1ca9001e361837d07c6001c70246c38d9638fa1bec6c306fa1c746e546c38d861b8c6da46c38d861b3c6cf46c38d861b346c446c38d861b146b946c38d3a1b0c6b2469d881a1a746a7440d87be103469d409384c2004c1a4809287bf0fec1ef8d28806b003c006825f00c2141c01a46b5806e276219ac33511c623ac19686b48e4b1e940e187248c7f2b8c39e88350d0e20122e2c26313ea17122dfcabf149915b655f88f2851f0a3c3f042b3851e32cc159863f19950fee14783fb0b7e32d22afc56d0abd1f6e2b687da8fab1f543ed481f9e423cba40ecf1f1e5d203e7908f2c901b3c7c796480b9e0a3c4a404cf051e21201e769842490073ac476248019d5e3b123ffceb11d851ff67578ec28ff73a1c74e47f79cbe39d23f9ce611ce91fc67308e768fdf106472442db9b7e0b6a3f6cdc105b51fae6ca8da88fd3364c6d447e79b2a36aa3f2cd6b1af9002e0058d5a8fc7002c6ac47e199660fea147c7e1051e322a3f0cc87193d0f0e7c083c288433dfc1e144099f023e121fccf7f1f09035e06b8d4285db035c6a0400b81ae002c6a242a985da34aa06bc7e107f2108420480d7055233ca3f0c2ed1a5d1f7e1768d2c87873e0c1e1403d9eea00f22afcf650abd1f6e7b1855e8ed73d843b547d79ebe1daa2b6cf3b0ad91f5679c856c88a33cdc22846d59e6a1142213cf33084d10967708424883f3b7c20f45779dba15dc36a8ee88aef15dc77a47d39cfa1f4673387239ca21b6e3658e3a8833382c20c44019c1210021ffce0707fd1b6670183e28d97) (q (ReplayFast.packedGroup 6 0x14ac29b85310a7a14ec053867d02aa2af43be415595c629b45388a6904c605540da8ae30cfa0e04143828315d225844d08367131618640f881d30c6619040c48256836b2b9450e8a9e831306243dd415595c619f456387a704c627cc5758a4310522adc56181550dee2b8401b8257036a1dd44c786ad15ca26841b28a7915d129ee347868d04ad20a61318ae30f4e290c0b28ac30dee2b8412b8719016e194c1c8473b813a028441d464b821a2c9c08740a795c619f405340c3955e2a02053c5a9158a029429585370a6214f429d882904c616a45628117014a2b8c29585370a6214f429d81470186208454a8add0e76029c32584bb05551cee55b8aea818729ec56f81850f4e030c5668adf04c62a3c5488ae914f22b943ba873b006e1df412481f1014217ec05b83910ca62b840b08aea959b13a4239810504b628a4124877c94f72b7c0c287a715c62a040618a7b0efa092440d81f7159a2b9c1bb877b134e2ba453c8ae490532b3c5718829157a1df2568c63310a6095a414cae304c6045c5698ae70f4e2b4453d877d103620a456681f695a70ddc3bd883f06e52b46131811715c62b4455b8aea95a32b7c540877d0492206c0f880a115a21e9c0b08aea95a32b841b282570e762b941c08a8f06e620fc449898a86cb17ec05b865307222b2c573877b06ca0dca567cae30a6214f4053818515be1ccc2e88821055612ec56e4acd95c62b2c1018ae110621cfc0bc4acb87222d641c74a7995be061457184ef04fa096c53c877c95932ba41b98b1906d91cb6571872d0bad2b160b5816715c614f429b8ac515be1cb441087ba958b06140a187a715d62b0e57186f710552ac641f898a93af00dc4e289d715b904fe05a8390814b2ac42d4813f15d22404571852b0a6e14f4052877b13422b9c4c5898f0e5e2b0c57489011342220c4c54ac395ca2b1c5738ae315862b14410877c958f2b8c0c28adf10421df2562cae715c62b7c06184ef08ae188451080f30f76096c4148a289587142c5754a9980b602e2052cab10a6214f45618ae31156029454c4ac382862b7a560c0b515b92afe22b82e8957b20840a18ade9577206c31d86b8956b2b7c2778ab494fb29f45714ab9931e0ddc3104ab78f4e2b8c37b88aa956b012c0cb461b95ca0aec30d4ab18cfa2b8a556c12f15ed1c0607c81070e0107264f981c895532b8410d8b1f042d2a9e0a18aa3848a07c254fc67d153b269c4c5486b828e11b20e4c87f10d507160e281c902ed093612681f08977124441884ba9533124441a883115ba12ee25d8ae0952b2b8c546c7270a4d20e641c8ae2897702d4109413f897604fa543c68b15b904fe29585370a7a04fc57187df10422b7c0c28a78827f04fc26f45118bea144253ec831105529ee5578a7a94f32b7c3208a78907320c441c4a7b95d6290c5704a79828628a209fcae30cfa2b8c0618adf10421df2061cae3030a04fc3d380c30efa206c41481f694ef026c1b74a7585ba01dc0864a73839600cc32e825a94df39345738e6d1cde1c7c71c871c83972b7408d80ab0225070e6a38d490386072c12d4a6b882a299e05a838a818f065c063879894cb21e4531c9a7131903260f880c903e929860b282c68713183c1c44a5f823e048457b486786720a6c4334a5d8252096a52cc49f04fe11aa529c08500fe07ba4a0c55d128129362488831043526ce57282e316c20baa1b4cae9013a0da42b58b6b06d52576574833b11cf15841b543b5907e00dc1da89928a4f1a2c293480784ce09723f7cae912ba1eda3efcae30cfa1df222ac9b3100d106e47389b30835109e22a84268aef26cc2bb47598eb21f7a211c8e508450ffe47283fe8803239420046c391ca1fba176c75905d90aa63ac82a881af1d6406b42a5854a23943ac86c31d450df63ac88e5054a0df2003c2a50eb2239400343e3854a1d6447283e31cfd0f7e152875907bd1a763ac82a50d3910363ac82a508190fee3ac82a507f5040e3ac82a502051f9600587e48fab11543ea455f88aa157a3edc4550fb5114622a84508dab115436a480b91ce202a404c8e71011107e4d9841e884b26cc76a8424936f239c780458791ce3c0a208c6750cf2095a144c9b70f090a1e143828915d1013e2c38509082209642d3804e948b19d433c82b0948705843d346858d0a24644c44a3f84a60c9451ac29b0715283640d8a0c8c7f2b8c31f88350e7e095c34181789453065c031819c8e2f1c5c5714a1b84b6189413f846e897f12fc27d8a268cdf19bc3a182a2940f172c6d246ab946228dc57c45ef95be1aac2f7879b140d285e01b89c9138a2b9c14e838a94272b7420a811305ba02c40308252941f0c4c2148af6941b20d439f8810853f0a7c5754a0b8f6e2ef43d94a09920e242412b4a07974e195a42fcadf0096091442f43359cc60cd47324a05943e1eea4b0c9a112c127ee572804110dd27c6248883115c2074410e49e99b2e08f46cc43a9874a0ea457b49e78f9e2baa4f2c2bf058a094a1b4cae9013a15ac1b449e395da2abc3bf46e5998a1b94661428f95d23a2c2dc828e93c32b842c581630429277e1528759081a1dcc2e649dd934219ec4c5431386220c4c57b49d9938226524ebcae70446088432f89d588ae0a4c1854367850e0d9c0508618813f027404f8618939f26744c549cb812e088c0fc493b8ad6) (ReplayFast.packedGroup 6 0x202c1be40079016001a1f1c80b07c52eee2b5814f08d62dd42364bb995d22a4c30c4bb787920f441c54af18ce62bc25dac673134e2652403c80704b52b5e0b689f915ad017e06f805f0f412ece240851a95af295c56b433f867e24145744975806e25d403d8ad297632b8c39c870e841b24340614203841a080c3ab407b872a01ec1c54baf8b0216343c04bad864a094c423886497570f9419b83dc97530cdc19f8376974f2bb4486877e8cdf27bc3374ba583b20d540588088923b053425084728e9f1d3474f47219b4a1c843a7891c974715ac0f849fd89f627f4224846c974320fc1f683f51316240457446078c0e2e2a475ce6311d639922acc55904e12e7e4ce8879132526067318e65020225224a9c81510462be2053c0a715d112a657589810a160316062879c814f029c254485995d2254c42c498193022baa5cec16515512e6e112821f15ed2e660548594972f2b84110815b15512c4e573830b16260c1a409c813105e1da25caca33149e28ba31bce630c3e39921fec3fd0c6d2e4e441872889d713ac575452d911a14b25c8c519096a28aa199c88d066513ae28b84ea971f02d4205838a901737141248dc281af202c06b8b471a79035e06b8d54968f351c6a48b471a692e3673d8e79067e24145744b8b8cf2229a5c3c84311ad2e162b78a8f06dd110e0e6844314852e0e5718b818e7e2b6a5bfc09d048a07c45bccb4903dd2ac61f48ab090cf2b8c418874102f113ae575858309d51a1e0c388668d071a0c343825696e727ac5404b718c6617ea58cc013001e2bac223858302c20b1a586c25b0c26026c03fc07f161a2c640674b6995ba102c01942af95d60abc28b829d16ea123a0ddcd230d962b7c6a88d53037634d43624a79851629e25a7c33b160229e45744b319d763af43a68e9f0fa1184652b857880cf18440338adc963b02740f84af3867e2404574485990b21fba56ac3eb15ed296e2fc878686e32ba41b88b1d06e51fae576855d15e51f9e3f587e71b2e36646c78d83169e36024ebc99d1202265235dc6bb035a1ae2472c56f151e2b0a404c011002e0c9414b840707151cde56e83250816197439b45879382275a031c471033a065c0318624884b10942c343ff884a20221bfc37f07fd0bb61768d549017035c6ab45878b0e202a2bbc5871e1d10662bb8eb71d99100620088e50832392a4dbc4011c8d20b62008e448aef15dc4db441f9da2107a28ccaeb0a32296c5734249849220b456f46fb802a1bea3dfc16f0f7d28363388a0c90e711244394965880e00dc20a8b6315b9255e166834112ad244e1a68ad490ab2ba42b5885490cf034c4b2484192262102430c42f05362182049c00d01250b3e1678b308e031c045724441858211044334ab791c619b447588068393245c0e445ed8bda2ada505c437067209e435749d194162ba2004c9d10011233e4678ae48d4710bc1a5829b0d4522ae4558ae290df21bc57246cb8eb21b2a5b3c339072d2d8e4d08673131d2d8656e80a9022525ae19b896a96bb2254449825696b3216c51c878696af22541584b518bb20ac2557caaf0dad2d36220844304a52d2e0f78b41829e2b7a59ec67d167720c44594b37887e2baa598c44112a12cbe767841e965b18a457347058c1e1e2a37dc44712a117de2fa85f705c907b60f6825c8cdf1c1437d45eb8c0e19bc45385eb05c919be303866e96530c4c3c64b2380c20452585c43b087a094a22ec9a108b9115622a88088a5314a4585814f15bd2c8671c8e40963f2b8c418873f02f11a7640b84c2881b103434e85cd037634d258dc9a1131d165656e81131626165258cc07500f207d258bcebb162326dc7658576959b20843dd472f85762b3439748c991922b82585cae30e662c2a586c083011e07d203fc07f010a07d2585c8210f752c2635e8b870d7d24fe3cd893e95ff331466181270dca2b7257ec88d1392262257dc07f15f514e65808377133a2bf2294caff15be1cac58485390a522c2c040864103ed2c2e29c8b090a5207c4320cae30c821eea584c67d15c5214e4468ac68f7f196442987be960f2b9c38f8ae48fc3398c5b48e6488371f8420d4385870a3a7a582cae30e4e20c43b44aff95fe19f45714b01920a2c02581c0fd16030cec5744aff8a7214a457f808103ee0924571873f0f752bfe29c852903e209243be4afd86762ba22efc8850bbd2bee04281f295eb041c332825a95e72bb42a28b6d0f851eae57389c90c1e1eaa1f9cadd13920fca578c9c913422652577cadf033e2c3c0ce4adb95c605e45cf876895b32bac250815b12452b5e1508a2295ab0cec57489050ef52b4e083825a953b07c404081f691ab161c46a46818d022a72567c35f174214b2566c99d15c92b1e4c98ba11311258654989608c2708843094ac58ac2153a07ac48d01ea1252561caed0b0607442a34abd95c6095c34681788d8f15ac14086c68e43369c3908d811b1506363ae81ed031a09724e7cae7060e2d6418247299202273a2f3c7290bce0a8a55bc7290bc12a564808a799342262a536cae10b1618b2293c52715c5211657282e916a60b9a288c0a10a222674422461b95ca139c30d482981621e8a356c0d101a6094a31bc3f115ed0e0639a876104b50d962c38f0c836b2b7c0c28ab483132d4c1b7415582c2248a053c63704b9029605285a915c6)))) (q (q (ReplayFast.packedGroup 6 0x1afc2fc819680a700ac029468191061d0c340406380c62b8a3eec8e304b91f5e47a89c113211c8e57280430f420bdc17447138b723a2231cc4810d5d17363eb803a8b1323d44e28b6280c719f403145418ade2a3c236406380c6206c3be4063981e2404031450d84921eea206cd5f17b21032270cd5f17b2277a265cb8d0e4513065c687fa88fb2e342c442a5971a2f646af880b0549001e5ec8d5f000d0f7e5ec83de82072f6408144719abe1732156cd5f0fc9002e6af800b1ad635fa01ecbeb007900ee5f5803a83bf2e34741418d9abe35a209ecd5f1acd04de5c68e8480c7018c2808aea80c7130425a84c90996131c60d8c0f029e12d4265877d049220840cb84c1026e26c42fc813d031a15bc2ae81df12561b4c42589f913ee11c4575847b00c611fc2a088311705063626084b50992132c263846d08fa216c51c80430b2e3064573413d981e053c25a84cb049220840cb85f9136228a40ce84c10992131c28c8c170a1a27ac50e8a11143e2bac5b0847108da142c23d806308fe15bc5738265027a1b5c2f082b104c218e460a8bad10621f740218713031904de607814f096a132c3be82491042065c26084c915ca010c09b847d0ade15740ef892b10961b4c23889f913ee2bac23d806308fe15044188b82826f303c0a784b5099628a426084c9182e27ac575847108da04dc284847b00c611fc2b382ad10622e0a156cae1055a13843ab4c1b8ef62b9c4d28aea98332694575454195c22b6c31f849115ba02a410a447d88da11dc425854103b2075412987b508fa2baa60bc3e108ee2a743128aea982b11c460a806289c301d410b43e18ade157436942ad843e2b941f082ad09c1305623f886c98271cfc51c89eb10f61552028cc1315ca01443c64c13936217e435c4c0b911a302a608c14f0aba11da607caed181e241426084c703ae16045754c0f8982131c6078ae715da1dec1a681d70b022baa607c4cb098e130426484b5134a2baa029c0530f4101461fb805096530f845944c0d934219f44c5403584a61ddc0218034828b05143d3405f8086017a5b0c14f0aba11b2091c25102462d82605c9a10cfa2762465c67d102104de236813708e10f8e57283ed11950df66af8b8d17b20df43918bed07c526a65f587db13511436224850d15d52bbe56f814915de302606681f6980f1bdc25d4c0589be2ba2601ca8f013a2ba20f0caed1202212a0d4c60f03520782600c88d13191b6e36d837e97ff05943c54bfd8e7e289a5fdc4fb14492fe627c819697ef28e44f58a2487132b744e4838897eb04a4071825a97e7021c0368ad297e3216c56b4bef95ca13e41714bc7829e2e8a305ca2b14462f1c446860b15c92fb672687e11c9d2fae5758f6f0b1a3dc25f4c4d30c3e2b9c28582d1053a101c185423d913220d44084239847a08e412d4be795d223d44d087b2940f2b846c18d8f140d2bf6576834d0b0a2bf2476c16915ce18344764afd95da2bf42a14b3988ea2ce423849cf80ce18344e74be58b0a2d425f1c049062a21125f0c3651e3512f625e85c6911f061c44741f98bca07e25efc6e30845186e572825b008e186a028c0510d712f76141878c83f3184c12d809b03f12c961c98b2507290dd626f833b06e92f6e2ae81f69397053c4e54b2d886a157447b49cb848a272a4b3c3f512cd2b5633e8ad491db2cb447643fb87f62f66641827b19092f3e4168e5a91ef13a447b48819102221c12b4bc3829e2dfa2dbc5850676158428d8b7d0b6d2eee1298b7781660e2a5a8c4350b520d3447e4afd96ee1522322c4350fd508d622b82350625090e121864487f70fec08186e5195d2b5e574899d0b8d2b5641082aa95a32b9c14884130615299e57487ef15a218724eec187030a12aa4b0c287050625824b3cae905060da2453c27f0dda2ce423a48a58d7e1af458480510492065a1f0c3e115a921464ee8b50900f0e9c4b388068ec32b7c022805503291a0630686808dfb096c14080ca8d53162c53346818cf6229a2f3c29d0b1629aa1dfcbc915d627ac5e18ad714ae09ec1df89011232045c57482a10c1a289c27d88a70bce2b9456f8283177517ae571881b0ef90efe13d8bc315ae295c1df86810542095c513860d054613ec2f58bc30d020a8413d8ad704ae183415185e715be229c5728a57144e13ec1df8bc915d627ac37e8adf15ca014413d83db07a60f64351884d10a20b945748147050e26844b0877d15be2b9402882e5050e1cd412486a9032e065430c886701761d845e746fd952a2ba41418bba8bd72b744e48afd132a0f644528ae513421bf42f54bcf8ade2b8430981f68d0309ec5e48aeb13d62f0c56b8a5704c2059c571873f144e2af4387877d09f612444188add15c202d45e7882115be15ac5dd86f104f22b9434080df0eee190c5364bcf84f62b8c4188aeb09222ba457080b50b162a5420580df147e0734536466d9cc619b47324bcd816a2daa5e5c37f1b4236da55bce63156e39925e4c87115c52f160358055021d0efe13d883f077e0dda57ec96915f92dae5b5838a978727dc4388ae2978317fc5dc4b6b96d60e325dfc049038a06625dcc4df12e20e44055825a92c32584574437386d6020c1b9492995d218ec5dc43a1874224a25dec16102790dfe405837e8847202c211438390160e0a3f6c80b0fd90b6e40582da86fb) (q (ReplayFast.packedGroup 6 0x246a238c4710d99176e44189c50bb520462038924837706ec09e41df9cde077a3f0c83115b51f7633e85ea8f531cfc408476b8b321ea2371c4f91c6d180614a825a8b572b9c4e485aa884f18042d8412d998a04b4661403b8abe109c01e876b081200ec1e146b9882a2cca341c16d185d192e23a8b3508dd108e133898087970f2c211463f8c962b7227bc40b027d02f6576834d15fa218c0ee80bc897f010c1744483911a2f5223cc5771e350cb6471832d084609941e5cc290dc50cd671c8ae515ce393c18b8b8c83cb23a419a41919cc6399447587dc82a7064435c40bb83be1f84537402995be14645758029189e2b8457184791892312c62a876f089207940a981d101760f2c28c876f13ee27e431f43cb95ba315c43d84bf0905054e0f28adf15d600a45718c491896146462a876f089213dc627847915c2162c0a98c490052315428c876f13f227dc31f415395ba054c43d84bf167211fc25d8ada82a72b842c58add172e02d42058ae710120a745358a6d02c20944436892302a61894095831f00b602e41e5851e83cb312428c802915c631543b789f713f2112456f8aeb1896313c23c8ae103ca07440e68bbd0d061c5a5decadd18ae21ec51384fb0905079628c802915c6312462a876f08922b7c5758c4b029e313c23c8ae10b162ef40f280291892315428c876f13f227dc31f41e595ba2e5c404887b144e30ac27d8b39182a11fc0f28aa898af162c5738ad910132b7405a840b0b162b9c14e880917761ddc03082d317e602e262ac73f15c5314e72b86469893312456f8aeb00522bb428c888318a1312639f8ae288f314644418c1118921a3434784790e7e314223ccaed056228b427d847898a32f5451384fb187d313e5718831170513de0a784f70ace11b2626c53d0a5607c2625c51913d61cfc3b74c4994723044441868d0d1e19645164c11933a220c4c54bf995be012c5fc419395da16040c9480789f62ce2150c2b105421dba391cdbb070500a60148c4915c62bac56f872315ba201c014884a900f1cfc241c48308f22b6c2248c0f08fe2ce2391cae30e7e20d456d4479829e2bb436983e10a8211e4235455990361ef21d5c3ab100d0fae2cf83eb0ab1185e2168c108053146456f8aeb189230fc571873f17aa22345738723112e25946258ae1053a16045bb81d10052306c33e8c4d15ca2b9c57085eb03a2259456f8c1b005a1e94309861709220aac1248bda989b30ec0b0886d182318946084bdb829e2f6a014c897111a2b9c14e873f0b022b942438c4b15c207445bb886d088e00a41748457172e2b74345871698971cfc52147238a322b7c5758c49187e2b8c39f8bd50e45290e4188ada8e47225c39f888d15ce290c4468ae7053a224c44b873f0b022b7c41881790e1e09ec53d8add0e46098c20a8b331875290e56f8ae103a2306c14e858115ca25945bb8a4300860ba4187861709222b6a624cae509f22b7a4c3c987163d311e1dd8659145528d62c08253090228d25e4c88d13d62f22569c06f15a531066a8813c85e30bc41724bd5944e2f545114a43888e290c6204c458cb20a845154c4393ca21925ddc3251775120e241847b167131062838c3a987f10b45b04b3386aa2cca521c143148504462b081108e4b1c946a44b7786aa2dda61ec4f9182130ee24086fb04a5191e73681de85e30bc4171462f8c8e18ba61cc99d14f60dda61bc329173530d60ea81d904a51c8e57282bd0e4530ce026804b0f0d30c601b82f5131e20fc1754c2f8cee29e2616c30f05692cce058838a89a726c426948298eee20a20f9c1f3166607d2615c76f13fb27f45134c2988e21b3a5ffc33712db137c335480792da201a10bcbff042d309e73681df1d2507fe0ff820107150c76731831d1cc9202e40581de97e70c245f9838c8f4b2b9c148830f061109966a38d49038609943d24c2583a22b84611cae3170320c45c04c1986ca3d7460c4c218086065a335c39507220a443354c1f951e2a021bfcdb706fd297612d84570569023604687a280f70e5403d8a5c983b0a5c1c54c1b95ca012418a82e898333c6c79489a98daa26a2175c2eb15c92ca64468bc8961f0a5c3da492195ca0ae45944559848e15623aec92103bd0bae3c68b0f05d51a9627c8b6089a7134c35245f18be21d7260bcae1016a2b845cd82510429303e248883109762b845a480b504292cc64f588688e273a547538b310e263aea31cc63904a5302e4188ae08c9702d43254beb892205e25ecca7b131521ae2ae886a899726744418994800f001c1be84cb175b0c5c71b43ef87de09c25c6c71d09952d3e57283ed05c92c264418a2e80c7018c33e8ae2943f2b8c39987ba80c7018c56f877d10422b8a3d3c1470f4d277e5ae8a94874b02ac09283a5019d182612f8608919720bc4654489869a1222408c831102126b61a68b4e93230594109419183221af249acb691257197430a49219c9e2b9c5728e39062e24d2329c65316e1233e22889a8874f3acc1d38eb490b328e443d8a2e9017393c5738e431cae26b23fdc8f51815178e2f189948b7b18cc2de40a790b2029a3d4c3ab04b51e963d287a904b9110e0a18442847309244108aee83af365c11c8d9883270d340eb418b8316064c3c746a5919e17c435247e5881624820bdc15b02f515060a785408e87223457846bf9612) (ReplayFast.packedGroup 6 0x2092166c34b0599083e187820e84670c3c18a8232863f184c18f8b9a884321740d8431d8d0e094a11bc8f511c108ce11b8232841f0a4418541018c8e108418e810103ae2f7a03fc61300fe096a102c205041e07da1f7caed151e0fba208c82108212dee12a8ae0955f2bb4557441188221eea5bbc2210446186a59ac037081e16ca599c0a50ef123864e2868b0ee90ace5758f1709460aca22dc45b0f39237e5728301061a21e446f824d91c22b9211dc819049908de11d823704b510a6090842881130764044495392a6195a03fc09700fd2b0e5758581132d2afe0e885850a352ad60ea81d90ef12ab62c28bb2949b1ccc33e8a4c94bb2b7408d8b98949b20843dd420d908608324fec22113f928b607580f7162527f60a6860287bb101c1ee49e98cfa1eea1c1cda1070526a66218252930f1124511497d9132166a4a8c9f713f22cd24a1ca3910f628b2490c8ff12060eec21945598ce2156248dce71026d2396576842d0b02146a46cc71f1c71235e4fe8a2291972b7c1228ab4910f26140bc42cd859a2c3a40fcae71c9a1c7c5c647f98ff227a4392459795ca26c42f48596897f2b9415e84be89a72b9443d84d28fdb2b9c727831718a50d6616683588e3b09144be467b882217aa30bc8d907e5159e72b8c2687df210c36943c38ace0fba01ec03d0785182e4418a268b6b1a2c471459b8c1a2e2a20fcebb083d15ee147841e8a8b26dc72d45439d7a107a211c4230c6d11362268638818715c42cd406380c6030a299c89911ad110e0c284428a2b0cec2bd44219c9e2b9c72186171cae38dc18b8646827f161409f43e395ca0b0c1f143f987f21082196cae310361f7a0efce3915ca191c0ef8e631cca0cb438e45058b0a2dda263c33b0b69109e3198618841b2a3c106418b95ba062c213448796f6151211ac1030d8907d673882ec83a70d3429940e58ac202740fa40c395d600a406181d315c5030e0148ae30ff6131c4f58ae315d62b9c39f8adf15ca13e428285150052150c54780c315c2160c1f58c250c160394243867d15522b7438b40e595c61cfc07286710e2d03965738aeb0052131c571854315ca0ae41ac8a8f13d6030c57085150a0a2b7c27c83eb0c1630942c18add081e2e5c554823502c203920e9cc4b0a3219ec39f81d28fbb239430c467b9822220c33b867b0cb21f8a305c225043e2482072cadd0a321cfc5ea8b5b13d622544498b8309220394129806114ea182a2a1ca8f0a3230344d0867d112a224c2d98b73138626ec552894316e21cfc62286ab102e232a299c5810a85131e5758139098e10b458f853315c1131e33e8ae28273131c09c47cf9c6e185a352c12905220e3234ec9c1173d01f602d807c8ceb3ab475f46178db2191c0ef871f1c9e1c7201dcf2700750f6e216855d158504e6575813915c6146456f88830e7e314217bc1dd05ed074e4d8885b14721dbc513844903a6221c62383b30c662b8456188e50ac21862178c9c50d16263a09ccae30fba2b8c39f82f107b604e2197cb9b065e246a11acae10eee05845544233846a08cc18941398a322b7c5758c51112e0bc45728ae304f600a43bd858915ba309458f813909f22b842c18ae715be306c3298adf15ce306c30b465380421296054861485ef2b8412a84a485eb19f42f542f195c600a43fd869d0ca62bac5718adf15ce0bd457282b916de1bec2828ae103a2160c2cf8141077a0bac18a891b15ca0ae417582f70cfa1cfc27c8adb05e21c3c5f58a4d0dee010c5998adc8ca72b8c34e8aeb0d4a2b7a1d9c6750ca50bd657282b905ea0ecc17546a58a321cfc4c38c508d3b2b8c3ee8ae30ef62b9457380290b122bac56f8c0d112e19f461887ed15c2160c39f8b5b184a1a9409c82cb0d3a10b427c855d0c2e14a428d469d8e7e19f422e8a8f13d62dcc3e7877d154a28dc518869c82732b9c56f867d09220aac1248ae509f2306c09c46a5885a1a923f6c67d163d1c963928d4689ff15bc56b4139829e157454e861681cb2b8456e850516b6145428c8ae5094a02bc27f847f02b608742ca8049010a039422b825b14ba0bac09c8aac89ff2b8456e8ae504c212940578c4502b608742ca84ff010a2afa361c5771e36128c794881f13510d661ac89508d07059c34144018fda100216dc2db080113063f686c288130b6c361403d807a10221fcc03d07f104de09b84c097eb04dc74c42ed826e3a5a0c6c2ed0319035e06b818c870736f41c1413d9aa604f25f2c58d15d525d64e2897489a7134c5724a4394862b8a344cb5d0d1104460888aec8ab31564571474392021d0a5f1cbe315c923b60b388ec8b6f16dc5764ba583a22f92303c73d0c0d2e461cf858b066e101c056829d072d1efe0b587be8df7004437d46c78042007436343eb89fa0faa4abc0d11749218627d8b908e2710bc4ab4339867221821bdc29f06f50a3e389828e8963023c5fa44af895e12c42454beb97d604325dec99d13b12cd61dd8881144d2a6656e811d15312cce05782528d2f024434b4b0d848a21b257ec2491539017e162805e94df0254315421b81ba0236051808c82ff05fc0be825284272b842c2821880bf05fc02f4079842601e410d42e9892205e2028c05105d11b6e6d086da8247048c56e4a6d82ca303a48dcc370c2523ae2f285611619214e4e0885291c72714265486d8aba))) (q (ReplayFast.packedGroup 6 0x1bc571867d15ca13bc54a831d15ce08cc44a8a21112612fc1298179016209845c0849113222e1a037cae903122efc26f40518092136457185a90cfa00ac57284ef065a14ec29585310a7a16742d180a100de2ba44808a8f063a26843d9898f03f62b9c01b8c1b00ea16a4571867d00de2ba44d08901131e00dc18e8ae7014201240e2802b15ca13bc225853b0a6214f4010830f014a1c1c25f805104a62084130807100e6018c32e820d011901d603a8ae504ce052411c80af0466180c07888a480eb096c03a892d16e503c60a98556815f1c1c028406f8092136457185a90cfa07140158ae509de0cb4225853b0a5614c429e859d0b46025404d80a504a6010c42282e5107e0d74037830f01e22b9c2a5890d06ed01be021809b15c619f4277831915c202bc554806f0332208439387ba80df01bc292404989b207140158ae509de0cb4225852b0a6214f42ce85a300920c14574809516a6026c052825300860b9c07f8ae509de010c04d8ae30cfa2cec4188199113630241c040ff95c202bc55480ff15c619f4410877c81ff066406083808093136457185a90cfa00ac57284ef065a14ec295853d0b3a168c0f9804901ee0b7c1198ae7063a2ba40c4808101fe006c57740ff95c602bc570867d15a62cec0cc40498a7a14ac19681f315c616a433e81c500562b94225853b0a6216742d182a30092010c17080ff15c62e0207fcae10446087c1128613014a03ac07c82530312152c315831d13422b9c516841d0a062d9407f8a0e86332b8c33e8319062a31ba18ccae706ee245c48c87e0860b240454789a106cd02be11080ae85472b8c151802b15ca13bc4228ae90b522404173883f15c616cc18e853d0a560cb40f981c50442088c01b8ae7060a0884111801d0cbe2baa182c25b145a142c57542a395c22e02057c223065e0cac198825a811b2b840578ae518ae02343d18ae912022a3c18e89a106ce2b9c60d8aeb04bf2b9c5cb81e784b6115c1498b12838b2b74097413f92022d8a097cae30e7e1c3a066c319173503260378b648057220c57185a9153e245c48c802b0c722b72015c90d12022ba429d8531005625c4575402b95c619f401582490ef900ae2d4890115d2269c571867d131a00dc48c8917065a14f406480cd0a622404574853b121a31a4052844b012a094c12f888f12322b8c33e89170e5a29c429e859d0b4600ac0978ae3038a04fc3f08ae0825f067c0a881e70609033647587e115c103262d48901121a0334143891915c619f448b853115d214ec4d3898d006e31a4196852b0a7a16742d181f3189a03244ae836d02a2096c09781c509c6135426287e1113222b457084bb173605945c385e912fa0a8c5738323139d138e12d8ae30cfa1cb4225859d0b4617e457184e317361f8457045f9833200c4015805914fa1d2c44c8178860b2b8c3f08b9d0a6503366388add0a6216a44808ae90a762434571830515ce069448c867d122e1cb4196844b0a7a0334124877c819b053c2748037178e2f6c04a888f145206740668bb915d50c166388add147214c42d4890115d214ec486841518d2029448c8917065a112c295853d15c6053c33e89a70e5a26341828ae30cfa246448b83bb0a190c160f881f71666296c04a84ef168612cc12987870f6201842fc88b911620c14066832694b707c404a888f04a6065c0218a5a98e3246448b8638966714ac29e81f1153a02545994b1d848a2c7218ec9010ef5028e3bc831c8117028c0454a7d815602c405282528c7329f4571444b88962ba413c8017002200545be863918e20a6c5754c7195c616a433e80010a7614c45be87b5112e0b041af8ae5134e09bc0d285d915ba00dc1c580b50fc22b8231cc63915cd31be04d825b15c619f4577cae30efa092441088eb18de2bba53ec8990e1d112e225827714f931be4338ae098db20bc41b86ee897b1bbc25e4a7d95c616a433e8b9315c9112e29d8ae30b522404225877b15cd189e0a78626841b29f4106437584fa0dd2635c87913ad30be6178aec971724045c58aec870f2b9442d8ae514720e1a225c44b0d5d01d60418075072101de043807707210626574818906d90206574808f03120202390cd75140e36443904a639106298a634c01f003202ac26f83908103023c040836c98cf09243dd4c65873e02ac08d80ce8643019c307832098c7183c1f94c618b160e5a0bdc25b0c2605ea62fc89705722fdc5724c5d85361aa23f0c8990fc1316e57689010da51d962fa8a490ec9198605b80b50cc102460488aa298b310ac31288f6903f38dc40f4b6595ce0c0c5b2830898af00341a48c55812a1e8a0e1c1c30ee62b7a628c81b0ad6026c5a5c24910422d2a627c24910422a740a78ade98932b7c124814f032d176e4d3890d0bb52b2626f8ac88e3b1c7456f497f95be09144bf4c4786ee264c622c88914f530260a48c0903411b0e78b86c315d5310e0e88ae11609114600c801b003a1bca159c2b308a130de44784ef09b930c62c0829d0d721de2617c5830a3530ae31282930f3930560a684a108dd2e665768a8f17312ef643c8bbc9767177c5da44e593fa01fa1e1c8351165092e27285a104960f0a551c14f1545195e2fa86569733210c3694b8b920a240455f4949828e180a193c32712911a7647a869c93d30c14078830090bb20844f44825812e) (q (ReplayFast.packedGroup 6 0x15223a5c8f913d6307a2a5c42d0a951cf614e8415072d152e12d86250a951cb603b825a8e23162c5dd46ff939231aa0c9caed087e16a40c946f584aa01940d845ff89d217fa361cbb1022d129e57284a70f611afe122893a89c32bac14e880483bb076c0ee8778881b13842068ade8d7b0a741eb469f923a2d5460a469b95be010c06346698aba19a4576418d831a351c06b82a91a4634845a28d488b1b2bac2c68ab28d2f13ec52544bd897a2ba21cfc39f15c91a2640d8c4e80e721ec0394687864a26a233dc24d0f5d193e0e8894081c72bac570815b1552038c491462b8fc22b8a080c10115cd10462088ae28c1b2ab4576460591ea238a197c32f15d117ce40d8b4a8bc32084624420f841e2b9a1e1c671078516ae42e8ae28b3723d45de452f957e2bb2281c73d0b35131e2638aec83a7074c57644ff97e22ba2264caed0f022f4c36944bb94fe2bb2045c0d10115026604c8c64891b24643274467839e1a5a219c2d50d0d0f6e1ed8aec86b311141ac43b391f60eca1d7c3af1d650fce011801f03850f5e2c5838c86e32ba413e839b06e10eae35e82490d7d0d76574839b06e203ac1c942d78c0e0d72162c4df16490676239850303390a1614a82c683d71bd436b40bd90262b8a042cae30cfa07ac05e82d115c60f34268873f09920f141ec889715d6162c14280b515d6162c571870f02f2124441884bb0c42044c10e815b010a096c31282950f3907ae05e82d905ae190a05ec0bd15ca0b1415f8643112e0f641e683c5017a2b9415c8ae315ce21c416283d7057e295c39f843310c627dc4fc8a7b15d6162c14283ab016a289c27d8bd507e612444188c0709760874310811313ca056c04287a303d601d21f9cae314f605e21d5caeb13ee2b8c4fc883507550a165738add0b56183c41a829f07e6253414243ab8b560a7c4b48ae71392183c2c5888b071624344a689950dbe1a7c34d86890a5d02f605e8ae286bb045c5da42d394821cac51340e993d6048205ec3d7079a03a445780e90e7e02f41e283cd07b2225c575835d053a23bc16982630a320be43b789f714f60eac41a817887572b7405a8bea85a723bc169880510ea2baa1aec73f15d62fdc573852310e2295c56f89f713f2182c53d835d121a27044d3899486bb13ec53d8ae714ae162c39f8285053e181414a85ab06ba124455e85e10c1a228c233435d95ba02d43e3858b0c42044c0868bc100ee019c574825b08ce24041d585f3113a13fa142c38b171e02dc56e883518c502f61eb83cd112e003400a826115c61cfc05e8aeb0b160a1457183cd002a0f5c00680bd15d6162c05983c507b20a741ae838b0cf50d761e6801507ae003405e83c507b21cfc0748c5f15d60a74575858b15b202cc44b835d18c21a2c50b89d718090d760598c610b16225c56c835d0a320be451380b9010e189412d80f9100d0d7656c8015002602942468083010e1f341058a12850b2b9c4388a5713ee27e4158895114f6178430688a308ce1eac476829f171e2b72074c73f078a0f5c1e683d9112e11240748285086621c40e286630a322b9c56f84fb15d60b4c43a8b750b160a7405e80b3091e0e2c1cb892502b6243433d84df15d226741ae8add0c56053c05089d10cfe15bc143846a8cf702cc2ed8b6909222e0a325c30b00ae0c02310cadd016a2da2252cb9708a22b8425286f28c3f1f3c57244d589aa2ba2308c2670ba917e654b8a9b15f117de28c8a2a8be32b8c393885c8a671c4437f85328bdf2b8c41a8b828acb15ac2b245b595c619ea2b2c2790c4d15667938f5b119d124e575879d167e124a004c8370011155e04a81cf03e1152e140864a8a4b053c2b58b79178d12a611184a8875f3ad449383ae8a0728a44a744e395be20842fb875a89b32ba4141885489ab09d41b544bf8856234c29a42718b4209c2254c09b03dd129e5c4878287632ba42b283b114ed112e2778844873f097430f85f086bb23d42da43318ab22b8a0fbc1d1173607da197c09b073e0dba16fc2df15d90cae14d87c8863300dc2038774860b2b7c41087270bdd0b86576890d05bf2abc5eb89e285472a3c62d423995ca139c5ee42339eb61b0a106caeb088e0a4c27541fb88ae08cc0f9c09b03e5071639988f28313005c00884810b0a0e2a0aacae7006e188458a8308824328e433140ff8e822b8a062c0c5091903c6280850914bd032e3998ade817f256c4af8af881632bac2c18154815f2b740908405022502965758c2b04b50236575829d09510206570861304b6180c05f8aa880572b8c0158adf0e4e217203ac25b04fe032a039c2b114821842038cebd162101be41f837680a30164018810e80672e5c32f402b8fbe0cb40158b2d16fa13a45b08105029e14ac29e8ae304922a743a9825b00a216a4571844b065a00ac274814f049231345968b7d16c2041429e852b153a1d4c12d804915d22404447807100e619f44d0898f006e22b4097803280a320845144033892200ca024c249104202544478a2880570cb429d852b0a7a2b8c2d4859d0b4600ac57284ef0cfa13640248897152a2ba402881f3031201bc040839b104208e45df825a80df2b8c33e877c80a3025404d80a5094d0126571867d0efa14f4295832d00a207cc02484d915c616a40e2802b15ca13bc225853b0a6216742d18249104208e462681510286) (ReplayFast.packedGroup 6 0x1f0e28388448f4f296c571464f8e7e27f2090c2d102410cfe486833e8913122457646458f862bb2151c2a315d90dae547836a856f0adc40945c386761e9a17ac67d14c50b664f585c282d31914576416782de0b620afc16902cd0576216864e820304043ae415985ea2b8a0abc15d02be05640ab8c1690332064571487d81ba292a414c34f105114262848aec8a6727d4299405381be014a29fc4490a7d2176007885c8a0721f428149d990f227622c9c9990b252a5608b87c8913b220c44e4a8d9106269c08b819a85b71f9c16d454990f621c216dc54905b529f63958a79948220e64418a248fd311244f586ec8df31cfc32b440995c2360c2e587e88207040c3ac433186961a4a154c9eb0df106ee6d684090552002c53c8a7d0fce35e46b681bb15c620cc19841bb995e040c41c81ba85532b8c06b82a90eb2348c0818727195e20d4338882105550abe0b182ae94ff09fc3834a7d9b062b8400585cb0fd129e60058d7b0fcd29de574834309b129c6575842b12cd29be2b7855d09752996221869a94bf162c575405180a22f140ca4a5b8e721c5a40fc81f15c9287e4d3867d05d5206640c8a1e94970d1453749fd90622b6a26ec4e9111e1372435c1d113f9144e2898ae6887b02742b0809183aa2a9a00ac43d10d5003600a800d186a024251fcb1d048a1b7e0a4825b09161b7a3f6c7ed0339051644781448fdb0414236437195d20cdc1b8435792020d5a3dac68b0dfd1aee574833b1591133e1a684ce88b7116c3da46478bea1aea05dc7ed0176191a2a6caed069a16a42a64a2d813a2e8a02bc05700da02e22cacadd016a10542ca80870d7928865808af315d9284e576855d085a074461749e38ac2153e284802b087e153a26ac4d515d1136657483f509b1275606f8adc8c57074461a8ae1000218aa275caeb053213aa476caed0aba23922e7cae30e66274a2b4c9bb11d90f9e57480950b9d0e2e2c0838a84e315a412383e704e120a600a80131051274e571867d159927460b28b371585273e33e8aba858f2bac0ad84a1058d26ae6628cc315fe1b9c55b49a993f227dc50e8bd88feb2b742058112844f1fd41138ae08b7b0cec2de42a795be28ec15349a59c9e2b9c3f887f7175a20b21d3c3a70cbd048644b82b902422b924cdc55d0a5d18b657085830c5925c60a487aa89ab0fd426a431b86360332179cae7080e0bca304c9f70c111ece08e86df808a03ea304c2b113f21822307c60f0dbd19fe574867f0f660a1c2a04607910a181a39acae5009613bc1f682c30e690e6e1cd80f900522ba219fc33f120225c4592495b8d5a03ea4aac95b15c50dd600e8374922334d43b989548a931c84391451b91ea244457485610a1315245be851a8a0314042848af68bfb10ac2fe4991912e021454a468593921a124bec9a70bb11d263a48a7892e30e6c574496d8b0a0cec4b64969902e209c57c46118576083a1d7c611075d02fe05f8eb292cf2bac149849f09251fce4868af30bcd121e2438aea8f87157421687c28fe31fc43f98bed1cb5144e03285130601258e12984811839062620a80b5052e0622362c3fb0d891b7e4e986de8f730a1c3dc495f869a2e3a4aec67d138229924adc73f0e1d0e5607580f90729255669e8c4092a30a2c5cf47cd81d61f32464c449144a10fc575453382d205b40b88532891316a4244455b951a2b8a2a5c021004600742ad854a842f232410b4215892220c410a494f914e184a4a6cae911ea171a4a0ca57111a289a3ebc9a10fad195e52b8482875b290432b40cf824a0eb4067493b91060482493cae71c9a1c7c629470594ae1c12162c33705892456203820e8513209c144436b8ade300c1b545c39476170a479c90111e5241e51c8b0891e726844c748ed9336263a2dec5811589105e20b8aec836f240c2de41b18ee62b7a02ec05d036e06c242bc5511506258a253c857094d23ae10480e491c727040d248cf889212dc5fd430788ae0a4c18344d595d202742b084d4919b14641854785946e209c4d58a890f0922e65278a31145522c6446887085d726345e8898a84fb09f417545d58baa2bb205fc0bf1d6922be2178aea818303040d048a5880e2ffa451cadf029e2fe244ec117153d1e9e2ad84ce840b1e9c0a38204912b2454466484d95ca0fd4025884c8aeb21e42ba488b92aa2f9a2f4c5e916b11f1e21f87c68c2f02dc05a8add106a1a2c30b479995ca13bc15d8be28baf2b8c39985d6892b056c24a43bd877a20fc623462784ee189a34dc58b147d0e0656f8ae500861a6c1c0879890ef2bac280849b0925218e571868b115521760a38017186a157454e485992ce2ba2386caeb0a1610fc38648558676137c1cb48459616094c240881384ee2c3a267c581099d1f8641881788f9f0a2c61c47318042008c57382bb08ae0a4c2858b12882f160420b416782ce177c39847ab83a2180a257c4af14bd17564f587aa8007175400183ae8f9b0e6c1c747c9939221e45da47c789de0aec4d247af94ae1e8a16ccaed120e2e62029c2d900a51eae54884c88f47196442c4787858630da0a2c2530ee205123c1caed12022e623c0cae509de012c39a475b95d6160c2168ad88aab275412d432f911a155217ecae9066e0cba086c2ff05fa043226dca8309b51d4e19b896e8a7f14fc3bf47318e6221da243caed090e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc5208a2683db177c0f6479d9106287a3a2c88d159d194e2a282ec827f390409f42af95d6162c157413f908a04fa2dbc1d10b6d117e5758581088e1e72225c0eb01f20e4a087c73f0f5d01ae57080190ca501664cd8aec806301ac02c803115c62b7405a810f09221cfc56d419f88962b920c7c90d08bd01ae0cf888d031e28a40358055105209ec3a28add02f2124405a810e831f2b7c0c784fb07ba295c513873f15c512de22484b709f61a820cfc19f10aa0652414c82910a2067c0ca885595be13a452b87450a41214602a806b0171148627c84fb0a422b92414c03100b202e2401cadf04a6223c4bf47e594962bb22a6c5190a161532382c62513c11bf64808a808183052406043cb95c2360c2e583ca8dcb157427242ed83ea26e417646bd8b962f2a35cc551150a1b5a344caeb0a1629c233bc03708162e7a336ce431c9e202c72b8e9313fa3ab440183ff1d7e3b04326c74d1d3e3a9a31bc91d0df918ae571868b0e2d17ce04e88e684331244418821889bf137c19b83968b7700dc4e489c11582197218fcae70a160c7a2d0c74714490f1644b8037078a26222a6c73f14450ee644b883f0772262a296c06715850e4e1c68b6d0725123e5718ba50c9e2b82242c7e515b90df63628c2917be39345738b8d13560df222fc9a713b1116e1b8825a884f1b3c6148aff0e490f7656f84e914510a3e74f828e832318dc0c88ae5062e2b9a1c7c9810cda2c1a1b1c91b022a04da19ec671106a22b2186cae504b6115c10541f395d612840f942d5827a2444691420b87da1b920f9c15b091d077614e858b082a2f320e9c22303e5040e69a8102827f07d4176811597da395a056cadd081e2a62047cadd00c20d8a043cae5061e29fa041c0b3067a3152036cae91212109a02bcaeb053a10ac56280830c4a142c270858b15c601b45768087112e0aec16a877905a207745728481016616ec2428ae9133a023c56e841500b630c455b869d04f6015c5b24087810e105456e812e811f285c3458a9a810f2bac14e842b158a020c312850b0c96021c575829d0a1610ac56280830c4a192c571858b055e1cfc4cb8165011e09ec575829d0a1610ac56280830c4a192c03684e10b16016c186831515ca02b45768aeb08561ddc2a6834d08b502b643c89a7156d023e56e88350e09021e0438add00ae016c186408795d62b8c2c582af0e7e10ac4cb8165106a1c12036cae315d60a742158ac501061894285808715ba105402d80b500da2b7444b82bb05a22b943f98a9e80db1cfc186806d021e124456d408795c620d439f863c81072b8c39f870f0a5a023c0418aeb0b162b8c39f838f010a142c21584e1053a2b74043827b07a61ddc22d85f30f75021e1c78aeb15ba013c29680870106162c1578ae30e7e101c042813f160202b400c842b132e0594285829d158a1384163887702461fd408a83a90922082c03380610b42074c1ab88290f160c941298a5707ba116c1668b1313460a1c22f892915e914b6571838f080e021458080ad15d6162c285842b09c20a7435e839706960f441a784dd15be174456e87fb0c990e3e1c78b0110a20e3c580858915ba268447a8aeb0a160a7429686b915c61cfc606867d0b66225c4a289470caa29bc33b87bb0cce18ac34448518b122b7447a8aeb0a1610ac270829d10a62bb45718c0d112e19542408a128d732874428438f95d6162c14e850b085613840568b01025e2b7420a86bd071e2bb4047808314d62884571873f134219f44d487bb07c217ca1c7cadd14d6288428581890d7219343bd8ae2827f2c04056801915d610ac2c5829d058e137c5c8813f15d62e44215858b053a0b1c5058b01015a142c270838f0032137c285829d082a2bbc42a888d159e2bb21c7c58915b904fe35e838f006e105419d8add027e2bb2580c0ad00322bac285842b09c2162c14e82c715d2282c26f8b91025e2b7420a8aef10aa2dac4468acf15d92bbe1cb833d0c990c46573831108060c2a569c2b110e12b360b6816f0821253e1118625129d2a5e24882aa93c310ac59c48bf90422b7c27485e091772ba4145861c8f6322fc45d87b08ebf2b8405a875f169227821fdc49102f104f61fd8c41027a2d1c362486f88ae1b96023886e86ff11c45e5837f0b962a5a1efcadd195a1b941ef49999332265248acae705722452564c56b16fd2b16575850b09252abe576833b155e302c4554ac380ca1e2a27fc56f09fd2afe2ef8a1e9577160414e86b88c5b076c316411195da1604088432386922aba18fc29d082a1932066c0cd0646184a066c0cd063d2ade4c582eb1442179a326cae70ef21934129422b84a208ac054821895670c4c5894aaf8b0607444f14aad8d8a30a2553c28b0ef52a6e2d480fc8cef19dc5b84a979b0230a238ccae110621c62531c27f185911be2398b5508dd0e0e5708d830b96362c1c142af855e2baa375c6eb0922296e39f8178949730d40b442db92022bb42ae8b8a8207040c69e813d1222348c11a42ad855a0b6a176ce7305d927f67398bf4826f39cc09b49b79ce22fd23f8c9b70fe121164db8e5c905b20b43f8437f9b460dfa0c6c18d1af1204e0c68d7a8017063400540d781ae35e2366c0d70015103620686cc8d9f103436746cb881a35da1fdc3fb0d951d661fd87588aab1554573451b8a362bb23f0c7e115c5) (q (ReplayFast.packedGroup 6 0x17cc3de8651112a1a64307427b95be1c9c52b8b31159a18a42e2870315b61d9c15341e59a6a07941f9837c83cb39345738d35171a07941be412d825a1ba41d7421594ae27ac4468a3b0af108163f381a98aee1f6a09ec7af042a11c44cf813c822f28ec3958a2a819f2b9c0d48adc8107128c5754049809e033a013c02715da2ba419d804918462b82024ca1315d5009e041827b15d215ac0138ae30efa208456f86f115d5009e102808304f62ba42b58ae715ca2b8c281877d0492208456f814f068a020c571827b0efa208456f814f04922b94573850315d215ac2748565004e020c571827b0efa208456f8ae90aca01245758083040a2b8c13d877d10422b7c25f87f8804f21e44d381170bb2098c5218ae10aae009a1a2c54914ae1cfc138844913f21c5c2908ae108e62bac44e84a90c4a0f1c0184205868a081456f8ae90ad61bc45754205868a2b7c0a7808315c609ec574856b15ce2b94281820515c62b9c5728503068a2b7c0a7808304f62ba42b584e90aca20041f38ae901062b8c1a28adf0786159402443e78fbe21e44d38249022e155c1318026840b152452b873f04e211244fc87170a1a1484570847315d6227456e84a90c4a2cac0184027911e094c01385e080930cdc274814f04f615ac39f827117061df438b850d15c2124456e85250aae1ddc59580b50092223c21c81cd040a24aa1e1caeb15ce2b9457188e3068a2b7c574847b0ff10d160418ae304f620843be42158d7a1eba041c08315d215ac10a8ae30e7e16aa10acadf0de22baa0d2c34302b90676574834507cd020e574856b0c6e020c5768435067614bc6118ae08107204c422863715d62ba42b2814f09d22b9c572842b0d8e085457184bf0b16020c447819d15ba0f0c0d287df134e19f401b847e842b10ac574814f09d22b945738ae309ba2ba45718ae715ca238c10a8add106a2e0a26ec58b08f6069413787df134e19f401b847f15b90f0e2d380ce833b053c2b58671106a0f0c0ce44bf95d22b942b5842b09d21b1c0a78ae711c6169c25f8ae515ce140c3938acd00e512fe0678add0ce220d419e819d913612a40ce40cf82d613a436384430aca053c2b5887d111e094c0298c590c2602a404d84a9047e033c25f447f849220845d48031178111ee10a873f15ba19c438b42158ad610ac47b84e90d8e110c2b2887d111e094c42380530e7e137462c861308f611fc56d80a90429211656f8ae310421f7a1b4c7ff06d1204e1388ae0900309c457047f984e22b821b4c3ff083e0da23d7cd811b162b845e587f906fd18de5738ae510f6295c574856b15c61cfc281881315d620043d78adb10e2289c569898715be124441a8a4509f625f4286814f0952188431b481398462b82400caed0676284a16ac75905a91a064098a068ab30d942ac43f98d022a5215ac32905690da678b8aeb1e0e128c1fc428185020da22dfc41f07fe20022b3c5cd007900ee5f08f290daa1ffc58b84551e1215dc78c803a8387070c1c7847103ea39042b38aeb09463c1c78b89271d3e1d343ff86750b7d1a5e79886d4822b26dc34b81149067246c1b186978e3e2c822afcf070abd16fe22a8b2f1e0e2bac78b84a311b115462df8696815b2b7406a80ac83d715440f5480d8ffe19d41ff88449003203441947db8d9620022a1c6d10fa20ffc2a183f88abf1f6c49e86d50c5a157c01e49278da23a9c22a87d5101a2cbc60c48d986ca30622afc55f103a0d942518f149157393457387f711b220b2422c80d165e20ce3658be1100300f47948800901f115459783f9901a2f843658f2907f2200636a85cc88333aec20c45778aee203a3f3c5771e390d961b2880e8fb70d9478e47d59d5a3b02368ceab10011b3636687e68d973d6c3ea46539eb61f6a2e6cf5b0b99193e7ae87d48c5b3d742e6462b806e124436845f3924e2b8a2dbc84515d114862748520863717cc57440cd8636033228dcad515c513b6486851a89d718ac57144458b6e2bb2115c22b15c1020e0e78082881b18b457042718c9e2b8a09ec13d081905ae276827082cf05ac0b3415f8d1e057a1d6c65310a104f609e86ca844f0eb456f4003844e000a214c9bb13311086575844509d50bde5728e37085108363458833115505f60328ae104aa2bac0be81db95c2058c17b417d841a2b84575896f02c6160c28b817d03b610824b7caeb088e13ac129427d95ca0f9413e49519342273a4a6c90115e117664c585d9122e2262093cadd0156049c0894409866e02144b7400b80161022493c8990e2d10a67208926880b1014214475f96f61d7a315c73f0c5520f674f883c925300dc20380fc923b101c15c8baa907b20f408a8eaa8ffb3a7c40087fd1d5616e4744813e822b26dc08a89fc8dd333143748cc2922303f434789508b5f1cfc2d742bf857e244203ac55d11ce01d2428ce4d15ce15144284911809613e413b8b4e86a30d341a8884a8177390c72b80ba91cf157448e4877866e102c5dc4593937e164a113cd99044e365a0c8c02300420e3a0bac17302ea064242ac01900360e3a428c1f511b204fa36cce370c3e1b644fe428f851e2c42426cae500960fd4141884d16be2fba422c99d12990c6620a8a870631108603c8420895712ac0ae4117822e262a414c28b099511c623886bc84172b9415c83150415063e33e818e8f5f) (ReplayFast.packedGroup 6 0x202441e80431d4e30445978c2515ca00ec03583a6824f246c1b183171369001e5c6819110aa05d413281d7000e33146618aff0dce108a092c12515c62bb42ae891315da30942434125911a009459483bf13f22bac092874315d215ac1fc8ae5123a1bc4342860915bd0496012810d95ba10545948aeb053a27e44fb888d077e295c57182710e7e19f4570894103ba1aa405a87f315d21dec4d0834f132a043446384910f1e2af428d8379048608bc28185510e3504362c5829d080e18842ca808f021a189434d887502c21262012c02515c5048e47a8852819f30a44cf80ce822b0a2c31741138cfa1f5a012cae7004a2bb44898c2511da2baa06fcaed0b0a07442ae89130a11030e5708491106a2b7420580b50eee24d203bccaf06fe04f46628cc315fe1b9c39240738e4e146a024cadf1a421dcc55640439d3e20f4368880e804f2b842c580b508162e5c1eb8b6b0ed61fba012c271004a2b745738743004d0096571804915c62b9c012807315c61cfc573802518262b940138aeb04f613e454789eb0dfa2f9441a8491063a2b84221804300ee19f42eb407795c207442058351016a19f42a782130a1a07a402887fb125501ce39f8a570905012639f8ada808720d424884c90da62bcc20580b5181e317432e815b0eee188439687f4804b32643ac8d6d01ae0b5439086cd1aea0e0c20088ab1b06362c5708ae30e7e2b9c52b80271c9a34d4012804900862b8c39f8ada80932b9471b871f0a0615242bf89b110f62f3c48d82b1148a2b7c6918aeb144e2424290850d0d8a28cc51e804915b61cfc56f850d1a4638dc5728ae10b9620d46578dad17960d1472082f7103e1b6474a882f106e20d42518adf029e2b9c43d89b11e0e0c74205858b181e18c4018815b0ffe19d41ff87fb00ee3a7c43b8a850af63a9c74480c30dad01260e88a69187e0d9c436404395c62bac39f807313ee27e45228049029e13e428687e9004e2b8c0a7873f15ce0c74208804280e72b8c01288b115cd010e27c883509222b8420580b50b161a8c60780310c2a056c37b864304b61ddc0218a75005a065a024cae3148a175c56f402599321d646b680d705aa1c843668d75070610044558d831b162b842e58ae30e7e2b9c52b8027063a393469a8dad17961514419802515ca0bdc28189b1022a01cc56f8d23029e14843628aeb085601247448e931706124441a8123022627e45088a450562282428682610c6617ec33f81ab09a6099c05b8adf0816162c49c80310b32299412d80df030e049c1d5412395c2110c215802b03a22cb45b0858302ba239c255810500d62774029825a82272b945738ae1063a01247448835106e20bc6578345103e1f4c3ea873f15ce21ec52b8a2f147a2e542518f070c621ffc20f83ff0cce030e3188ae702261f4474f8aa51296251406141139e0e106478487e7127a156478b8f1880ef19f448085e280e72b34039402595c6009439f8ada804b068c0138ae315be053c573873f063a124441a8025148a044c575402595ce009c571802503462b7c0a780770639044e56f8ae10886139c05a86a30eee188409281cf0c86319c4478c2081bb126c469823f03ed01de47c8ae1016a102c41a84910b220f845758c0f0c4e013c215844302b623dc3bb86210226048c50d402595c620d4248802703462b7c0a784e715c22b9c18e840b016a03742248a4515d6162c35184430dda303c3bb815b0c421214089825b024a01dc3218a050ec6009445f40dd95ce009c57181a301b904962738ae10856253c10e40dd863a2b845d2882f106a12443338be5181e0594480831d15c22e943338be5016a102c56f814f09ce1cfc1f086d30c4e2a14545867d0a1a00c409280df01ba190c3b8861504fe1502092ca5717d6019c3c889a1111a0cbc11785e28247048c5298247024a234a0d1cae310421f7a0cfc6d51e2e23520ccc7d30faa2cbc0cf874d0ffe2c5c0cc419f9d3e1ff43e8845500e23c24102419988aa08ca0bbcf0706d1026e78b8f070fa61f542a18e9f0e9a0da2013cae7004e2b8c04d8a570e7e120a04dc09b15d505ce39389d281372ba404d8aed067615842c08c250a1104d639c8ada81372b8c0138ae70136295c39f8482819f32640b98c288137026c57540bb939221e416b409b95c619f4573809b15ba20d44e48a570e7e2234067409b95ce09c45708ae315d205dc69a8c99033e348c36281991d1635b416a8d750eb2035c39083830b96360c6c58dad179621442dc8e9f03461b3420088ab08fa1ffc01381df01363b1c5978425026a304c71c80bb1d263a9c58b8b83106a32bc1a281e50fa2106c78587e70361067e5738215004d0666573802704f62b8a0bbc27115ce009c57181df01361d1209ac561005610fc28a409b95c2162c30b8ae908820b0c1f28371009e21f419b840b05662b7c277844302d6223c3bb825300a6010c309819902ee066456f8ae9031e067c1728135050e026c44488408137063c5748adf02d6102c19b82a70fbe09241c0809b0762048c1be417790ee0e440e081bf02ed0df61d28af6856720843ef41df95c6009c5738c1315c906c678b881d1e323cac329803d0566173205dce4d1c72390472b8ae10b96360c5738d6d0176077c0d883ca868b2b842e58d831ada32641e58bdf02e723a4367842702e61b02153c671106a))) (q (ReplayFast.packedGroup 6 0x94095813f021a2b74012813f0076010c1388ae1016a2bac14e858b176d010e0958ae30e7e00ec6578d350086348c11a800715ca2b7c27c814f1c7232643ac8d6d026a035c16a87210982009418b8e4f0fee2b7409f84151d3e3cc46ba8f071d8e19f46d682710e4601dc5708345179e39043ae80b5066a246c41e828f0af61ff41ff8f090fce2b6c286849100a22bac25181b10351010e012813f15c609c4570819900862baa0ccc27115c22b7457481dd15d504fe0038ae515d62b8c09f819915be04f43fd8ae883332b8c39f8821034504fe0958ae30e7e00ec57584a31e6232bc56e8025000e2b9418b8e3919321d646b6813501ae0b5439084c11aea34d47838e4f0fee06ac56f8d23029e13e409e823515d23a243a6847d033211446d682710e460d1403b8bcf066a202c336813f1d2a1f4c33a841f06ca06c4365803d033e17320ccc0071c7232643ac8d6d026a035c16a87210982009457283171c9e1fdc57581ab15be04f4744847d15d223e46578d351a4608d427c814f02562b8c39f803b09463cc456e8d751e0e3b1c606867d1342225c20e8dad04e205e4391834500ee124419a880b027e3a540cc85310a6e14f403586ed006506c629b853d0a56068c57e807483572b8c39f85aa834719f43dd4177853a19542708c3a826b035c366412b804a09c402b8ae081bb2b9427382bb04fe0c3c3c6400795c6001c57680dd0aba2bac2c08c25022223b42a38ae9120a026a06ec42d15d502fe5718831157e04d2003cae3004a068c5758007089210ac21885490e7e1dbc28c80dd15d6001c2158ae3089200ec39f876f149e14dc05f40dd853a162c0f985ef15ba20240ee8ae90cfa2e4a05fcae30e7e269c33e890d0fbe2e9c4418827154a05d44ca40078bde068c012803b15d6001c5718add03ba179c5748af307a2026e33e8c10800f2b8c33e8ae30e7e1c5c05f800702ee068c05f803b15c6175c3be88270e7e2b6c248809b0a1a1e740038aeb004a309406e886d014204aa0bbcae30efa209c39f8adb105e23e409284cb13761ae40ba412b95c61cfc47c8125099605dc0ba40bf8346015c01240078bb63a2c6d681a30b9635b464c82d51aea06c41388d831b162f2c5748aeb013604f471b8e411a6a2b8c3ce81ab1a461b1465783450c3e3a4c3ac80d70e421c8c09f82ad0fe211f439f8f311e2e128c01d8f07004a2b6c2488837105e1f7c124882701ba063c0928e4f017e001c3ff86750fa616fa06ecadd10fa103c0a7856b184a152c2d2859f17b607e4066805b0062147c1ea88ef05ba02c409580dc81372b8c04d8ade8363068c02b802483572b8c39385aa834b20c456d41a384e22b820cec0610a3d04b61f2819c80e3326458b8071025a0a9201cc5f515c620844d38acd0072191c0f6403b8076009457181a300ae2b820d1c8310e7e2b6a0c8caf311f2179a0bac9bb138619f42618969105e1f1201dc03b02ea2baa034c06915d900ee138803a82ef2a1444540079a6a001a093c1f505da064442a81d7179500ee64c8d6d1b062b842e582d51aea362c01d8dad1795012669a8048819f34d464c8adf1a461b14067410187720b8a01dc03b0e5616aa04dc72b159a208452082270ba6175c56d86790eda0a8201dcae301362bac56f8ae10076049c0128aeb15c2026c0e8855d0076040457284cf0f39049e574813d034a1e7457241018e7e2b840ae842d0aba2b7c0a784f90d3e11bc376849b093a049c4d089130cfa2b840e8890d166a05dc570858303a20fac1db84a50de6094412c810082ef303444b865f0a1a2a72093c95515b904063328afb141d026e5718aeb1a6a326469186c51ada0b546ba875901ae1c841c186cd08021fc401d80251a462b7c57081011a462b7c3fd8e4f0a8a049c33e8ae1132224344b287fb0b160a7439f814f12aa2b7405a809b0ad604f419c8ae50f3a220c0d18337172e318426f83610356192a04dc7fb1b5a19f44aa8e4f0e7e128c74482ed02ee3a246d6874d0ff63c5c33e873f121a2b847988f070e2e1df456d8caf102e209c41b834510163a4c406809b1d8e0cd40d18125099622bc16686ef09860a1c54285b682ef143474487fb1c9e19f4570890d1342162c251814f1e622b746578b97068a202c749809b066a132c49889450efe112433481f1153a02841c7867f0dc62e32080cae91d1616e409e847d15ca38dc0c785db0f3a04fc56e8caf17221c4c6b68d83019e393c7208e5715c2162c7988dad03460d140808b971d260e3c33a8b8d0fa605da0d5c51911ad068e39f864315b6124441a89d5011d065e64c83de807700ec6b68c9905aa35d41388ae11b06172c6c58dad179500ee01d8aeb02eb2bb42168c250fd500ee138803b004a2b84575817503ba174456e417595d6009401d8ae315d22b84021c67d0e5600e428d8acd0086277a01dcae31b5a09c401d413d8ad61bc2092c73f1466293c305403b9a6a326469186c515be049401d880b068a32bc2f7403b95c22bac0128c990eb235b406b82d5055a04943908723134a393c2a281271a6a348c3628adf00763b1c5c18043880e162c14e8491106a2b7405a86a9181e0f4c0b0815b011e165439b403b95d6128c78b8f0717062b842c58e4f0a8a19f474f8f31092220d456e8caf082a07743f98c0f068a2ba4744816102b6390c4c883ad1d26) (q (ReplayFast.packedGroup 6 0x5e2013c02715c6206c33e877c804f009c0288aed03a22b84611405195ca01445738ae31826000a028c003004e014461281e080a32bac028805315d207741388ae080db27ac49d405395ba2552028c003004e01445708c2505c101465728883004e000c57181d115ca2bb448680390cfa269c4a2899480931c542e0403995da03343bf4027865a0124576802715ca000c4f5893a804f009c0018ae30cfa17aa013cae300922b94013805104e200e2028c67d15da2ba409d8729054618cc4fa85de80732b8c0248aed15ca00e4570805100a6009c0248aed15c62b944d3890d0b6625140668ba680a70774575403998262b9a013c27115c601245768ae5010600e40288ae500922bb4571802700a62baa013c06d004e2baa041cc1315cd01b65728aed134e2ba44808083027618cc547867d0f061b5c442892d13ad014e028812115c62b940248aed00a200e40c7802715d50146572804915da2b8c029867d134e2b74303805100da177405d8843047a226440b8aed1106164c4838b9514aa15f426d8af881772bb456e8ae50c0e05b4546406d80922bb4571816700922bb45728ae315ba181c028803900da2ba433e883511360b4405d812b1086101c19b833d134e2bac285829d0642192c185864902de05c443f8917109e2ecc460897504ce052409f416f95c601240288aed15ba2b9430384070cfa20d4575829d05a20c8432480bb0a160c2c09589a704ae14cc51c8be9110606620b3c0bb15cd04fe5f4867a8257101c1688aed15ba20d433e848d15d60c8446e86990f5102ee6098ae480db2bb448081b707dd014656e8ae100da2b8c56e8a0d00a101b6572826f00ae2b9a028cadd00922bb4036891715c605bc57281711766273405d89f3039204fc4d3812b15c22b940248ae3007204fc0368aed15ba05c405d8aeb03920a7c48b816f176600dc0428ae70a16192c2c588a50bca0924028412b95d2020c54781e309760dec11886950b1901b656e863915ca0124571803915c204fc56e8aed0cfa20d4303889b010a269c0958aeb15ce101c0b6858b0a160a74036864b15d21794162413f95ba176c576403995ca2b8c33e8adf060a2084524817b0e4e00e2099c1670b69014e5448a470511009e57085e703ba110c14e8af30ec60c945748053151e216c013412195c202d4168840b053a142c2c5864b01d32e5c26f40cd97ae1b5a05fc341059d020e5748a8f0ea901b6547885b141218cc03683a112d501265718049103619f43be403d962e11e440e864f007a18b436a80831e51026e1d980be8093000c0748ae900922b9c06680e900922b945738ae9000626c41468a3910b6165c43d81970b522b8c5758581013616843f188b70cfa20a2066cae510b628e42cb89b1051a2b8c43d868305ea2a9c45b87470f45026e5728ae91362216c22489eb027e151c319856f12061862024cae315ca03a4574800310b628e40cb809b0092065c5b780cd15ba308c57085e715d5026e04d88830d6e19f448288ff12062404145813f0b422df4090805915c104861dd87e0819b19c439f871680932b8c57280e915d226c4001885b1472065c3ce819b16de16942cf85a9033a03340748ae900922b92066cadd0e7e048461189e715d62b841798581053a02d402d8061172e2c4c39e80cd020e087412d825104360ea4099845e833b2b943d8894283372b9457489b110b6112409f8aeb076618cc47d87dd15c103a65728003032e066c49d80e916fa0444575419b889227ac0888aea8333129c1cf4197832e2bac0cc834d02b906665708270832f2b940018ae315d619f451c8883135a16044398197082e131c2d08a250e922ba20cbc5810cfa220c4d689a7172617744be8ae90776278c41c417b8f2e1c243938764827f2b944d889ed13de095c44085e881d300ac44180e8825b2ba4141812c800717bc56e8aeb000609c43af41358e8e1eea095c9190f910426279846d08e60414256825a81e72b9c183825a81af0a742c0849880ef008c3cf817a80e3079c57340518e7e149a024c6730c09010e148833e800f03cc181400380862bb42ae8aeb085a014457081d1185e000c4898ae28007010c575805115c20f6c576855d085a07446178a211d8e001c71c8c990eb235b409a80d705aa1c842608d75070620b42c18ae50d3e00ec01283171a6a393c5e7891b0006053c27c813d0dda2ba474489a1009219cc5b1819b0a5200dc44b8457053a2ae4019850b032e3cc46d681c2809304f457489a1029e10b427c86ed14422b842c181d115ba2b8c33e85291636262c01b807680072b7c0848025000e2b940288ae115be010c5758aed0aba10b40e88c2f0d3e00ec56e812b15ba00940038ae5062e35b464c82d51aea1d6406b872100a20e0c71c8e4f179e2b842e58d831b16012436d875d136e2b7c3b98d21026a1304416891b00862bac1ed8aed0aba10b40e88c2f14423b1c2c1869f007634d4571867d0e4e14a422b8dad0a362f7c19a8e9500062b9415d8731006600dc58d898f15d20fdc11c40039e62000c1c28355180e01c43e1412b9576105405a8ae30cfa1c9c4108a970a5226b42068457112e067451a410d85d6107403bc897006501c6283819c800732bc56e8f070da23a9c22a87d5165e157c7848b17000601c2028cae30e7e20c456d404380862b8c41a8b828087) (ReplayFast.packedGroup 6 0x2b8a09ac7270e82232a099cadf09d21c72006c55d0019045e57580a50c4a1464430811708e904ae56f8245009622a2091c68f0bd904563528108821b268c1f6837682132bac2c58295071a0e6c249410195d6128424a40f38c4a02c412940a995d6160c2168ad910de02a2071c35304ee1bea029caeb1e2e128c02940dd91ea0bc206bc04b09f2021c13f810080fb2bac2c1842d0c4a1d6c05480b108ae146428382530a3a27ea023c11d008e0c5403e40638582018a067ca5104d50336398865e8187220c53e82d30892125a05dc4e9029e1fb447b40a995b20292053c16101ad020e33a864d0fa901e608484ae80ef2684480837680bf045412b401f829a007c00d862500bd01764d088f5131d014621d8353056d013e027874f00a1014e5f0836500a601742b3406b88860c8a034c4e10901000e0018add09d5009632c802480c70d4c195405f8036007c03b405d9e521a5a029cf310d95014609b86d0809f04dc3ff404984921eea01ec0dd16ed00d606e861a806708345714009857e2b92001c03515d609c45708003001207442e14003865a2bac0048033006a00ac01e804915c6000c4f5873f009e243433e88b90ad22b8c33e8785121a2e0c3be8837105e215c4b4404f806a00cc2988537007a2b9c29e802b04e2038c570800315c614ac0048aeb004e167c2d2840f057211440288adf03a607ec06686f280932b9c0ee827115c100f61968033006a00ac5e48002807705cc57140398c02137a019caeb006a3094004842d0221009602482568013308c0048ae280172bac21f8ae715760624019400980122ba401c800915c200d4575802515c2002401a8aeb15d2244c01d891315c2074439f881b0b06257c14d800b0ed100ee18e8a12804b1d7c01289130bcd00e6575803515c2160c57381d1172e179c482834d181a19f458d8897053a105455d80b50dd605844b1806117e618ac5c140338a16138418f400b980e030a004c00915ce1fec574400980122b7c33e88210ef9002601a8aeb004e2b842c18ae90012145c0ed816304aa1084032817d02fe1bd415e805f00ba06cc091805301e500260048039006a2bac004800b15d22b842c18c25006601a201cc159007500ce47a867d08ba270c4d0856902461cfc0138a8f13d62dcc3ef8adb154a25a424888b900d61cc4086400b8016002401d832c8017002c0048ae115d600d40e885830c89002e57487fb0fbe2bac01a80270012002c028873f13d622e440b878515d22a3c47c8ae1006a07445758583004e2dcc5558aa515b612f42488287094a018c48a400b88a22b842c181d1172e0fac15c843f0a161f1c027807113ba08ac10d854f0f0e154c041400995c22bac01a858315d2009c004851703b6058c12a842102fa05fc37a82bd00be01740d9812300a601c2004c079007219f457488f51342262c22e8009103618ec550895102a618740e38183014e24bc38582ef0fb2226412b81bd0cdd0026744803915d223d43bd8c9905aa34d4340800b1ada35d41c18401134a11f46c18d8b15c2172c7278589195e3b1c004874d1e2e36b45e583ad0ffe00f401a803915d223d43bd8ae103a219f44d0898b112e107422e8aeb0b06009c2d1850b0b3a1cc439f858700662aa40548529045605944f8854f0aa60c4c28f8a190a5900f6798873f0f3a1d747498675165e109401e87d3066a2f7c06785aa80f305640014053984a01e201ccaeb15c20f6c004c03515d2009c29588f90a6e02ec01a802b13d61cfc5748053006a00ac004805115d200d429e8537151e23e429d803880a719f43c288b90e96014c47940bb8006053c27c896108d900264f58ae9151e1cfc47c887100121a8445e88b5112228dc5188b7315b62a944178c6d0d5626bc134861d14ce1a4434c813480a31cfc05d4039804e2bac22882b9006a2b842c18ae9016a20443f782870272097c10d8176806b00d456e8954806b2b8c33e813315c61cfc01a805115da2434429802715ce0cb400182e10f3a212c01c8aab15d22bac570858b13d604ac33e85690efa25a445c87310f32184c575850b08562b6462880a482672b7c2eb412b95da2a0c55286dc806b2bb4028832d000600d457488f9109502fe10c8216817720840d14053954a05d201ac027006a2b9c196805115c6000c57689eb00a602fc5758ae108a213245c18a8f0b1602ec090c15b181d03362aa8c4b04f902fe576890d05bd00d657180350e7e0cb432b800280a72b8c56e86710e7e1c5a01ac02707ca0cb40018ae300a22bac57682c3006a2b9c01280bf15c2014c56f84ef0886033443e805f04a627ac39f8c1304ea19f4090818118cd0486570844310fa094c2318b4d15da09b4264856f151e0dca066cae315ba19c438b873f15c5014e01a832d004a02fc575875f0ba22b7201acae3006a2b7c41087de806b02fc570802715d6014c22180cd10fa00d2066cadd019a2b8c3388716806b223c01a40cd8e7e2b8a01ac87d006902fe196800300a22bb448682de81770f945c8845a81070a64559405384ea02fa028c05100060cb2028c05101762bac5768a8f04e227ac0298baf01062b8c39f8133170629b433740bb95ba2b8c41a8b8281071d7c012405395c22bb40c8884a80a3014c0288aeb065a0094138875e80a72bac574805103ba2b84611405195c62b7441a86710e7e)))) (q (q (ReplayFast.packedGroup 6 0x27dc4fc8a7b009207c40a8850e80ab000c023885915c9011e571867d008e2b8409c4047808e2b9c5758955065a1574001886b0b062b8c56e80030ff601dc06a80c1092204da023caeb12aa2b74196855d0006011c5728b9300d201541ac827302722b840e88583015a032c040406992aa2b740238ae5172610544418ae3065a01840348ae1027101a656e802b00060354575842d0aba21ac2c180ad0172046c05286250a32247c5fe4055808e2b945c98aeb085a255456e832d000604e457080ad019a032c0794047827201c415c800312aa2b7403c82bd16be046407c8aeb085a2b840238aeb05f60ccc03485e6808f011c17c8137092218fa023c00315ba2b845758583085a02940238055053a0c0a038c0f912aa000c03880a905fe04dc09c84910c7e2b82054c11915d601e4480800300e20434216895502722b840548967172602b412d4079865a000c00c811c80e32bac08c80f912aa2b74196800300e22bac07180f9085a2b8c4aa8add065a157401580030a321cfc05f8ae110d6160c0778079004209fc187849f0a3e30f4058806115be094c16c8175022e09845ab8a2680e303bc038811d8272032e0108ae30aba2b840e889cb019601e208cc32d0aba000c435815315c101c6077807081f3255420a8adc81e3124409d40ef8032007432f40ed82fa0dba049c4330d5a028c61a8092805700ac57140bb8aba10d442e80ba805700ac57088310cfa04da05dcadf030a02ea074cae110621f0457580b7071500ae0158aea81cf2b7441a838881c300dc4b6407983a201e40578ade8177000c56f8245017503361ad8466815f2b8c41087ba80572b8c33e802b15be02ba05fcae3014f20c40bc405b806e0aec0e8850b0b0610fc0ac8457019a270446288c70bce0a7405a85c9072602fc030805b0962029c24040af95c61c9c41087ba8057000c22180af12aa2b74219848100560572063cae507da00d2060c40b016a0d3453940af83a2160c21f802b11fa0d345718ae7087e00ac0e885bd063a2ba204cc1cd129101fe57180390e7e2b7441a863c80f3184c122897100fd00e601c819315d500e6057807900722a4c0a9809915c100e601c80af018e1cfc07080990ade030456d40e1815e01e45478098818f2b840a940af833220c439f818902f101e60a9832d15c2000c1228ae9013a149201cc00301c2035403c81a7031e039c00180e101aa01e40d38985144202dc0c78901122e2434574889907d2102c34985a902f203ec3be849110621fd40578ae1023e066c1ae80390916297c06340e795da16a4205875315d223fc44c888710620662070cadd01f6064c57540c9832a1d84064407980f204bc56e407980f22b840a94079891e01e404c40c781aa09141f4809d0f66102c20485a7066e1f2c44780b5125613dc321839d007e188c41080c6818b162c090409980061f2c01c8aeb0886065c401403980062bb40c7803912020d2c00b80110f9602d420586d30dae2bac224869b053621946308937050e0d843db86b10b8d00e601c8003048a035457483e9013a1ecc05a840b14be2bac0a9829b01d100e61a58003048a02d420580d515da063c5a480390696005c00887cb15da240462d86d708922bac5f2869b053621941cb8937050e0d843f7403995d20fa40b5809d01321ecc52f8039121a31745754039816a102c3698aeb0892054c14d803916ce056c062839d0732055c28040798816000c06a848f15da063c2b7814b016a03e4274819b12022a4c12280f10f96053c12580c100f2000c2478aed029603e40cd8a93029e03c4122856f033a184c0f7809718b22baa03cc1870ee21504076800106960024073899d01de2d240f780a1012e038431f80b904b2047403c40ef829e09145e180b509ca180c551811d0142046433f8201033e07fa076c14f048a190c2728603028a04740fe811880f301e424540e1909218e2060c0030496053c3e580f1048a13a405a840b01aa2bb40c78491106a072c31087f504b6139430981ef014203bc07680c1000610dc00483310b4e01e2060c88f0182068460780e117ca14fc47b419f92b20e5a0cec003029e091427480730ec1066e0018ae90ade0cb45e140f98ade03545488c03151e2ba412283e9066e2dfc17e80f90dbd052e570873f034901e6274814b033615bc03c8472833713a457585ff0bfa0a1c41d419995c216140e88b50830f061c06d86e0832f20843ef419183d62bb20c7c08515c2054a07dc83510561b0a078c4e900062b8c00e80210e6a2bac34483db0d8e1c145738ae901d621e43da8add032203c41db818f0d5103c60018ae30e6a2bac1ed84e90d8e2ba400e80210e0a0a1c3448ae710f210ac16d8c590ac61ed456e824b093e03ac24980f10322110c13980d9133a15bc04f824501f6063c01f8710832300dc33e89d6831319f4571418395d20d2426a418188922bac312828482ff261c48f40f9970a03e41b5417d81f20c6a0bdcaf707fa0ca42024177874609fc15a417589f629044538ae482c713ec520816315c905ce4868aec82e30a04574416f95ce1054289416793da21a20b2c04d0f11058e15c808682b32b842c18b96827f0924122813e80930914065804882a72b8c4188b8282932b9471c831703761fda09fcb0515bd04ee5738add082a0b2c0e5825a82732b8c418813794b6) (q (ReplayFast.packedGroup 6 0x13e575858302c203d2024c00902fa220c004832d0ac2074402484491716013c1a18c10809f07440978aea8093071435f8ade80871124058403f8012008c573802d013a158419d80ec8073289c5ea8987100d00c60bf8a26805b0fa40164007820e001a016c83f07ea2b9444182eb01c2263200ec009111a27041998c0116062ba441f8561013a03b200dc73f00120cb400d82490f75006e0e886e4801300e400d8ae700622bac027801d005a1cfc004854d08922d6c174800301aa2bac2c5808512aa0b1c09d403992aa2b72016c01d009e00c400d89550e7e000c56e80d515d62b9c14e858b010a05e40f980f08013007402780030062006c57388971106260c4bb8ae5065a082c30980490be22b7c025800909f22d3c14380390ade00b404f80db030d00e6441832d0be2000c56f80310012012400d8ae7009e007410586130e7e026427280d907f6190c4aa808e805b000c441873f0062260c44b801d009e2bac00d8ae707c2162c2248ad9061a0fec4aa8a5c803b000c00e824901ba1eea00ecaeb093e006c57382930046013c01c80030062101c2c580430e7e014c56f80d71106049402b801d15be02145738407089210bc21888cf0a9a0c043e58253007e00b438e401d892e248c513816109f628f400e8955017a05e440488370852064200ecaeb0b16127c491856f0006010c56f80d700da00742b58b3901e60a1c56b873b1262080c08a4057809e006c5738039000600c4203804315d61cfc0298adf01ae01b44418085093e0a4c02b8449119e153418580f7029e11aa02bc03911061cfc0278aeb0b16125c48f8a2680a702142c5849f15ce030c57280870f960fb45aa830f00aa27ec224818102c21a1a027cae10e7e02fa01cc03100fe2b7c00d8ae70e6602fc02b8ae0806300c456f8a4c806300e4570803100360abc57340398e7e02fa018c01b15ce000c01c884d1d122ba401c832d006201e42e58d351ada063400d8ae715ca0c5c72781491c721cfc76381e11e0e36b403480bf0e42360c39188d1179e2f2c0938933184e013c0418455165e014a03cc73f017e2b8201cc883153e2bac00d8ae70072056407d8adc80731cfc05f8ae080631cfc018801b00ae2b9a018c0bf15c1007e56f8245028606d200dc88d003e000c57288590036061456e401b8072007c00d800315ca2164040873f111a102c08b8031003e000c39f8641167a01e2018cae1014a00c42eb40a58f9604ac2d5407995ca219c4514039803e000c572885901022234606401f8006175c56f801f15d204e4570814f065a2b2200fc88d0196007c2eb8adf0072006c0408677028a04e4018cadf00060914570814f0062035405a8aeb0e7e295c4c38137092203143fa81cb09161894084401f95ba255200ecae9156205c200dc173003615ac1f08ae900f2166c07c8ae48037040c05c87331032007c575888d0152000c02489c102e62654096859b03c22b9400d801d020212dc07386c9014904b605c8819111a000c02489c102e62654574809d134e2b9400e8b791459040e5708152814b088c0f7401d828e054405280b90e66223405489c102e6265441f87fb15d20074096828308ca28ec4f284e2814b02e444680a900fe05ac05287fb15d1040652c825b0c261b240f740b9800605cc56f87fb15d215ac05282df0baa2f0c57040a5911a2bac4e08173132a04f44d38ae4803f1cfc575888d138205cc4ca814d03122b7c0a98ae10442007c08184c90dae163c22480b9014a04041638ad90a320a7c3d6822902ea05340c48adf02a62b841108103099201e43fd801c82eb2b9444f88db1142254a081c819111a000c02489c102e626542b781ef0a22040c0ba8ae483132234054807f029a2bac2508a570cae261c29085350ff62ba20bac88d15d61a7c224842b10e103e63fd801c81cf2bac312825b114e05d427385ae803b2bac574813d0bae2b7a00dc20b00062b9c0c98189003622344e08173132a1a9c073401b911a03e4054801d0036006406a87fb0c6a0274574418980062b9c4e0888d03120ccc58184d883132b9c3fd81888327000c32080dd8e66091456f40d193460fb406e4095809609145748183013a0fd421e895a8117076404580d1012a15840768a3e81af2b9418780d6831f008c1ba4181804200740c041838022005c0c1402b80562aba012c65b004905d651d817480bf29ec02f40ef803603ba0b3c89302cd03ee57180fb15d901ce0398ae2819b0334001418994ee000a095cae515be04ac1f141878c861d5a038c02b00e101b60368aec8087010c57640df8056037a0c2c94d15d905f6015844480b300ac02c4111805604420b5c2a915d905a601587e482c700ac476415d805614220adc02b091105663f98aec82af00ac0c9414b805605a20a2c6ff15d904be0158c2e824300ac297411f8056239208ec02b0c19046601583da822f1d0c576410398062bb207ccba115d903ce4eb8aec81c700ac3f540cb8e522bb2064c02b09990306015854681732a9457640ad93ee2bb2054c35f15d902965558aec81032404576407993d62bb203bc9f915d901c657685a902d101a60818caf0bdd015657381630bee2452022c4e9008a03241ee8297111d011e56f810516c100ae571867d00560744570813880570154196802b0006011c574809d0aba1afc56f873314f2) (ReplayFast.packedGroup 6 0x200c13c86b306da12c4514867d1159006e56f8013065a200c447826303aa04cc145801b1865003e0018957006a00c4011800f005d00c600f880300c62baa011c03501be010c0018957004600d4001803702fa2b8441888210cfa0aaa011c02310f2216401a80370aba2b84018826303aa051c488803d102a208c11d87e10142271c4de80131492267442d868f12f622ec04f824113fe17e42b885ad019d00f60018035006e008c418801305561a3c346810e8047008c017c035000600dc4ab8013111a295c01e802f10d227bc53d80ae807b000c401806315d500c601a825300c62baa011c003006a00dc011883102f2000c01a801f04c600bc53d4023808600d4007801702d2000c00f826310b210d40098ae105b6008c03783bd14f63114018402f805e004a011c32d0aba07540a38603007a008a01dcadf0006091457288a3115900a656f8003029e004c4658133009a0e1a009c01300762b7c001832d001a10d40148ae115c6012433e8ae280931cfc3f0401380262baa023c83510c5010e571803502ae2baa020c091014500fe07580f716c900e657284e7010d00de09a8727168100ce2ae8ae70676047c50581d503b200cc18f8adc806b2bac009867d0011008604b8b0c803709145008a03013e21b2009c581000e15742168c250181001e612800715c62b94441801302c62884606400780362b8c39f867d184a058c48989ad112e1c3c571800315ba105407787e1000e2b8200dcae3184a2b9c4898162800f001c00d40198042006433e801b15c2308a018c7bf1186059a017ca5702cd00b60e888f509da23ac574402995be091405d805906a6200a011cae301be2b9a00ac56b0045004e001801310b22b92009c013002a2b7c52088830cc611245758ae9184a0442009c883002a2b7c520866300262b8a011cbc3014e2b8200ac01515d20cb42b0800300462f0c570402395c619f439f80a6803b2ba421e83490116094a009c0ad00ee004a00acae30cfa0022009ca7b0011001e0038023001200a40048013005a004c003800903a20054038801c805b2b9421a82db174a3042014cae90ac200a400e85850c2e1aec19d87cc80532ba404e856106860fa407640158012005444681d10c2e00a403880fc805300242c280370b7628841aa810d08962bac14a8393020e04a44d98b19008228d200ac88d15d6160c0ab80fd0a7216ea009c00714ae1cfc446800903a21be42d7898709f6157416d801315ca09fc0868039002a042c17180410239004e2ae8a57130e148c0238030800f00bc573801311062b941878007005a2ba400280090b0a0a4401a80430e7e00a400480350026220c5728adf00962b9c1488585061e001c0168ae9006e101c20a8add009200d457384130806004c4418ae515be0c3c003804f007e04c4043404f80120cb401a8adf048a07445ed4049879e198427c8ae5061e1c04173883f01a2263c4828aca80530c2c184851900ce00a44418adf11ea035a014c0290522161405a8a6b00920e4a014cadd106a06e402780b70cc216c40c5897912e6097401481af035a1ee2027c3930cba0126510839a808700d4009888310be2b9201fcae50096089410f8b9b07fa13f41734035806a1ccc5738291005e004c4418ae5061e001c004832d03a2157404384f109ea00fc224804901c6105458989570612050403087c30132010c112821f025205ea024c013000e00bc01a8add0f4e2d74130888315ca2b9c04384fb0012014439980210892285403e80090b0a0cb40e8855d0182038c27a84f115ce0a44187883f07e2263c55c803702aa05041848b9b00ce20d4301878b08b2298201fcae515ce021c27a84f109f60cb42ae8291061e17dc01f831115a22e6c04c403f95ca2b9c04384f509e213ec196855d05220c3c0e885f700aa2ae41888ad1107e2e6c4fd860308a6047201ac73315ce0a44004802f0026220c572830f000e00b4574832d0aba021c16d84fb09e213d4224844f08a617dc0bb87ab15a22e6a017c02d15d200240e8802f120a16142ae815c805f004c4418ae7149a035c56f4013800e00b45748ae70042008c0048013005e004c0168ae90012074401a89050b0a15740ae403580120744608807f15be1ccc52088c902b500be0178ae715ca0c3c48288f50b0a24a41078395096a1c1a017c0c715ce0084011898b107e00d2009c007005a2ba45738021001200bc01f801315d500fe0168ae9000e00bc39f8ae700120a4457381d1007e00dc1da84cb01fa2b941e083c9061e0124380878d020a298c5724049919e0324575403f95ce27a4185830f0216041c5728c11099600fc4e28add019a01845758447092500fe1a68b24805f2b9c01180091206241447f88f507761614148892900f60e543358039020e2332003c02d15d22b9c00481d1112e00fc0038519005e248416d402f800e00240e88ae7005a2ba401f889700422bac009c5190a9a112439f8bd5144e13ec08c807518222b92003c00915ce00b4574889715d60a4c0098ae715d60a4c2c188970046241447a8929164a01ec2828007005e117a009c3c5009e004c0248ae5057203f428289c512ae2b72027c05715d6111c027850700a5015e00782bd00a72b94024cc11079a0f6447780b3011100fe39784d109ae0d5a016c03f0012008c573802d013a1584024818f15c9))) (q (ReplayFast.packedGroup 5 0x14572823715ba1a74573843315d601ac04d8ae080172bac33e8043000a2b9411b80350d3a2b9c47a800d0eea002c0028add08862b9447a899d15ce107421f802712ae02d4008831e801b2b94021800f0cfa30445758adf0cfa00345744013806a00144a3894513a21c62007cadf002a2b84418800f00260014485882b004900560218ae5006a001400a8add046e05f45744015802a05f401a401580862b940028ae90d3a2b9c47a8027006a255c18c80b515d610fc285829d0022201418f401183a2004c008801706a6047449284fe801f00d4007817d008600144878ae50d1a3044574400f8d1a2b7c5708831116500360158034801700d44e88005128e251438c400595c6001456e8047008600d40028add0d1620d401d800b133a15d4573800d086a004c1a986af08c21c32006c32d15be000c00680131006223c00f8133009a0e1a005c00515ba1a2c01a832d0aba000c574809d0676002c0028add1042156a005cadf048a00340a784e9087a00540f7880301fe1acc13c83dd09620db2002c035065a15740018957001e2b9c00d800f15ce00d421a800b0009006e574809d02fa282c0208ae115be00cc575400b95d616040464005801e2b9c20a800312ae00d40028a4d15be0914573800315be053c022400580162b840078ae7082a2554196800312ae157401a8013000a075409f801b023602ac0118963186a11342408be5052e11a441280e8803700d40078ae7000a2ad40ea800b15c2274441884150006255c009825b00720a44017885b133a05bc00880610caa200c5b287a50a321cfc51c8c43064e1e4c3a88788800b003c5738043006a002c57089d1082a25540018957086a1574009814b0036216c4ce800500162b84418832d000600840398ade800b096c148803104c6005c0a3803700ce01940028adf111e00a2002c005133a20c457380350e4e057c2b9879505161464116879b127e017c43f8993049e00f4573832704221ad4478856d13b500f6308824c806f2b9c01f8b650216115c23b84e9096612e446f8ade80632b9c14884150006255c0098779005e004406980610caa200c3d28b65098a292419381650f4100be226827304a5008e0698b228037002c5708831001e2b9c0018035065a2b9427382bb010e096c010807315bd002e01a800b001f010c01a8435002615740078ae50036048429c868f0d1a043a00dc00f15ca004c570801b0e4e048c3f0868d021d006e5708831065a000c4ab855d006a2b7c122814f09d2006c418882a8037008c0078ae5000600d44ab88790026216c4ce801b00862b9400980010f9e05b4087402395d2027419d843d03de) (q (ReplayFast.packedGroup 3 0x1e046128a3e8027010c196800715c600345728005112e0aec16082c915ce044c574801187ea0072007c01915c5001e021800715d5003657180430f3a0012005c95515b90006000803500b62b82000c043000a2b94007800d00162ba400880150002243c34687750025000633e800d008600d40138015000a2b9400780170866002c574832d00360004485887f1562007200dc8990fc1005e56e868b11c2242c48785f2802b0014572804312ba2b9a008c02700860cb421e8561048a2b9401a81d1005a0394470820704122b740ae834701262b9c43c89c1158d003e0058ae9006a05f4570400b801600340218035004e) (ReplayFast.packedGroup 2 0x571867d0012002c001800115be173a000c00d15ca001c007801315ce10cc002800f00262b9c5718aeb0e7e0002002c32d15d2060c0084001800a010c33e805d163e0002009c01315c600143fd8007001a2b941968ae9012a158404e83f5164e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008000000000480002000000000000020008000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008000000000480002000000000000020008000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000000000480002000000000000020008000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 87, 101, 157, 175, 178, 219, 230, 235, 250] 0x400084008000000000480002000000000000020008000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
