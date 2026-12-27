import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb956b236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a8c4)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x120890)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133e604be)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11e88c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12be50278)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219422825) (leaf 0x110619430)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdedb624c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x145683286)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1121a1) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1408d0)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe9dcc252)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1478de)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf55e3258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11d80a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13b8c6)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xde1ac33863)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10de14266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14267d284)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c668cb)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14d693524)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x147e88288)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x108e0a264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x19e14427847) (leaf 0xeddd4254)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125e44274)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12581a)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14167b284)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x134e624c2)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x116e2626c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14c691520)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19623445883) (leaf 0x146685286)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x106e06262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd2d9e33a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ae6e280)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb355f2bc)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12a824)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1546a128e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129e4c276)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x134838)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdcdb2362)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x143856)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14fe9828c)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc758730c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x10a16f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1622bc568ab)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11462126a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x109e0c416)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13d673282)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12b826)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x111195) (leaf 0x1498e2)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 9 1 2 (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba56d236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1428d4)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1005f93f0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1346614c0)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x4f01e)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfadee25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b736c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145e84286)) (leaf 0x1f63d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13a66d280)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb255d2b8)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xeadce252)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15369f28e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d82a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x128e4a276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10e615266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b1360)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xce595242)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1468dc)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de39c578a7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x148689510)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10960b414)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x12163b272)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbd5732e4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126e46274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdb5af24a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x141e7c284)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c678c7)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762744c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14ce92522)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x6a054)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x144858)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x132834)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b66f280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xecdd2254)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x1488e0)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc157b2f4)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13c848)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10fe18268)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x144e82286)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x122894)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1386694d0)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1298a2)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x150e9a28c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xff5f725e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc8589310)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13365f4bc)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e2226a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d418)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124898)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13de744e6)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x15a6ad292)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124e42274)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd8daa248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13f677282)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13466127c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x115623444)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe45c1380)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12e82c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc2d7e23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22e454889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x110e1a268)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x145683504)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15629c51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb1d5c2b6)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc78881)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf5de4258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d88a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x128649276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10de14426)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcdd94242)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118e2a26c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc658523e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x130e5a27a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17e2dc578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x10960b264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee5d5254)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf3de0258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbcd722e2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12589a)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b4f4)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x101dfc260)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c678c7)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762726c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce9228a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xc4581300)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x146685508)) (leaf 0x1f63dc798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x107607262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x11a804)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12a8a4)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a64d276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144681286)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x122814)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13866927e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728e3)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x129822)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15069928c)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc7d8830e)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13365f27c)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17a2ec568ab)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114621440)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10a60d264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x124818)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13de74282)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb7d68236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x159eac292)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd9dac248)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x130830)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x134e6227c)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63cc5d8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1368bc)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1288a0)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfb5ef25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc357f2fc)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x145e84506)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xeb5cf252)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x13625449883) (leaf 0x153ea028e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbfd782ee)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12964b276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10e615428)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xced96242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63cc6d8d3)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc758723e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c5b8a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x109e0c264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd5da4346)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1418d2)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121e3c272)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x149862)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf4de2258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbdd742e6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13b846)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdbdb024a)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd3f8)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2826c)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11f80e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1448d8)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13b66f4dc)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13c8c8)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x110619268)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12689c)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144e82502)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x140850)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14785e)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4d897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xff5f73ec)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x120810)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x114e22442)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd7da8248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x13e675282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb8d6a236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x15aeae292)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39b63f388329cd70ee433786549cd30a2c733c375069539961bb87f71051398e10d821d1b713986243871d08c9397e27c88b509e5397606480cb1b79396e414817310de05ba72cc2890e3220ba72bc255104539561b185469ca73854728c213041e36e2727c219042e36e2726c201040636f2725cc9b1955380e7018afc9c93380c57d4e479c062be2722ce0315ed390e7018af49bf737ec5094e419bf6284271fcdfb141d38f66fd8a0c9c7737ec5054de99bd2281271ccde9140538de6f48a009c6b37a44ff4e339bd227f26f6cded13cd38c66f689e49c5f37b44f14e2d9bda2782715cded13bd38a66f589849c4f37ac4c14e259bd62602711cdeb12fd38866fb89629be337c44a94e1f9be225426f9cdf31289379e6f989429bfb24d46fe8de7124d38766fe89229c3720741fb4e19903603ba70bc8310fce18343a54e15849e0902709c4f9114613da708c82300720272707c325066220c4706c48109ed382e27d84710989382622b8459107d381e41785f70eba1cca702c0c11049380e5788dc715e538064f4847913d5378e2b985750aee15e46df86850d0e20fa6eec829036e122c2b34ddf80be01726f6c9db1b8a27726f4c9f913f63796246848f105203ec4184de193d221b44f54def942a12b450b4dfb940e37345044df5935e02ac4d84dff9bfe27044d789b11bea37fc6fc8deb138237ec4ba8985132e37fc4e1899f135137d64c48867131537ee4d889af12d621744b64dff9bfe37ec6f589871bf225e46fa89691be225646f78de11bca37a46f68ddf1bba32a465388e89bbb377447b4ddf9bbe24126f6cded121d37a66f4891c9bcb37944964de19bc224f26f7cdef129537ee6f58df91bee37c46f9899b133a26244c5898512ea25dc4b5896d12ca254c4a28dfb1bce378c49289271242245469689129bf724d44978931017237ea6ffc99f135937f66fe89111b82244a6fecde3122937ee21e88249bd725ec6e5897c9bf337dc6fa89669bef37dc6fc8deb1bce378c49b8939126224944938921122a34ac4894df99be6251a6fbcdf112a937d66fa8df31bde25226facdf112ad37ce49f8dc9128137c64a68dc3129d37be6f08deb127537866f28de1125537966f48de5123537a66f68de9121937b66f68def194e32944734def9bba23d26f6cddf120537ae6f08de7125137866f28de1123137966f48de5121537a66f48deb194a328c4724deb9bba23ca6f4cddf1201379e6f08de3122d37866f28de1121137966f28de7194632844714de79bba23c26f2cddf11fd378e6f089071bc6379464f8c9d11bd37966ee88ec9bc7377c47d4de19bc2378c6508c9f11c1378e6ee88ee9bc323f46efc81f11f1377640d88ea9bb7002444d800a9bb3002444c800a9baf002444b800a9bab002444a800a9ba70024446800a9ba3002443f800a9b9f001442780069b9b001442680069b97001442580069b93001442480069b8f000442380029b8b000442280029b87000442180029b83000442080029b7f208440e883a9b7b207c40d88389b77207441088369b73206c40f88349b6f002c40c80089b6b002c40b80089b67002c40a80089b63002c40980089b5f203c0054dad8ff6002a6d5c79f001536a63ce800a9b4f1c240054da58e0e002a6d1c70500153686381800a9b3f188c0034d9d8c42001a6cdc61f000d366630e80069b2f186c0034d958c32001a6c9c617000d364630a80069b1f184c0034d8d8c22001a6c5c5ed000536262f580029b0f17a40014d858bce000a6c1c5e50005360625180069aff12840034d7d893e001a6bdc49d000d35e624d80069aef12640034d75892e001a6b9c495000d35c624980069adf12440034d6d88c6000a6b5c425000d35a621180069acf10840034d65883e001a6b1c41d000d358620d80069abf10640034d5d882e001a6adc415000d356620980069aaf0fbc0014d5587da000a6a9c3eb000535461f480029a9f0f9c0014d4d87ca000a6a5c3e1000d35261ef80069a8f0f740034d4587b6001a6a1c3d9000d35061eb80069a7f0f540034d3d87a6001a69dc3d1000d34e61e780069a6f0ec40014d35875e000a699c3ad000534c61d580029a5f0ea40014d2d874e000a695c3a5000534a600383a30009349e00383a100093496003839f0009348e003839d00093486003839b0009347e00383990009347600183970001346e00183950001346600183930001345e001839100013456001838f0001344e001838d000134461c480089a1f0e0c0044d0d87020022685c37f0011342619e80089a0f0cec0044d0584f60022681c2790011340613b800899ff07ac0024cfd83d2001267dc1e7000933e60f2800499ef078c0024cf583c20012679c1c3000133c60df800899df041c0024ced820a0012675c103000933a6080800499cf03fc0024ce581fa0012671c0e500013386038800499bf01bc0024cdd80da001266dc06b0009336602d800099af015c0024cd580aa0012669c053000933460288004999f013c0024ccd809a0012665c04b000933260148000998f009c0004cc5804a0002661c023000133060028021000d32fe002801f000d32f6002801d000d32ee002801b000d32e60028019000d32de0008017000532d60008015000532ce0008013000532c60008011000532be000800f000532b6000800d0005) (ReplayFast.packedGroup 6 0x20b27f4c28f064e0be27f3c7cd0f9620fa7f2c3f5105a208c129809c9ccf399c4194fe3905e074416c82ac9fc3208c052885301413f7e414840d1d2137f62e9882b036206dc41485dd104937d641581991e8537ae0ae815b1b7137e61338269104a37de20684429bff122c2774e27846a20b2714c82f05060c3c1544ded859a20c26f4cdc1076537ee41484830aea15a26f0cb5f04122d827edcfdb1bc237ec6f48e3113ee37b47148e271bfe37dc6fc8deb13ae27144ec8989133e37d44c489c512b6025c4114df592c625dc6fa898b1312271c4e2896b12da02a421c88249beb26144b98983133226a46fa89bc9c4f389c4c9899f134d38a64cf8e29135226fc6ff89d89bc337bc5104fdb946628c47ed8de114453f6e71889f31c7239046f9cdef143d38c67188df31be226fc7ed8e29135537ce4ea8df1137226bc4d889d3138e21a44e24df19fb6267c4d34fdd9c4a263a7edce251c4e2652712ce251fb63f746f88df31fb237f27eecfcd12c13f6e7e189709fb324bc1e689309faf2b8c6e88ae49fab2c746e78b1e9fa73f4c4128bdf04da2f827e9cbdf0dfe2f827e8cfd1105e310c3c08c409fa331041898c429dd73bac6368f9b18d53bae775882e9c43322c6ec8c8c9f9f324c6ed8c949c53389c4cc8e291f8637e44ba4e279c4e3f3c7e68e209f9f3f0c4b94fcd92b6257474c88229f972c3c3078b109f9305b44144fc7904e1f3c23b85469f8b20a424585c90ad93f0e4b58ea112d93f066df8dcb1b793efe24084f49f7b194c32c83b91b1a36fa7d1cfa30f460d4a7ddc5770aea39ca7dccdc71f71364e332865f1b260f046df4fb9839607127dbc82708ee209c3e785bd0a993ed62a688269f6711dc2a64d77904e352c6df8d771afa15227d8c4f31f56352c6df4faf9f5215fc7624fad8a8a209a7d5c4ef1ae213ca7d4c5810b0a39ca7d3c5d7090a13ba7d2c32506053e8e1b08f9b105d3e861a788329f3f20942188f9d8b9e110a7cdc7d7104d3e66048826704853e5e72e8035013d3e5604882429f270c2418a883c9f2318343584f8f8632043c17d4f8d9cba36f401a80a69f1720ac0a78123035a06227c4c07910493e1e16c82db1b793e1603e80811b713e0e14b82951b713e06185831710793dfe34186891b7d3df641284471ab6110a7bdc35f05060d527bcc72f105d3dde3588eb70d4d3dd66128761184d3dce0768eba9ee320ac0d9810903193dbe1a08ea89edb1b94378883e9cb3396417d4f6b953205fc54d4f698a26144441f4ea58d363a927b3c62b1b753bae775882c9ecb1b0c35e8dbe9ec71d8c3b3883e9ec31f9c6af86b09ebf00b44114f0d8dea3c327aeca4d14c53d6e37986de9eb310042b54f578d6222943554f55818a20927a9c82b095216ba7a8c28b1e9f0c9417c4f4d8f2e3ce27a5c60d0f263ac27a4c28b1e8f0c9c17c4f458d62229c3574f43831620aa7a0c74f119a1d4a79fc8250366031a79ec4af1e7711b42324f0d8bbe3c3279cc2f9111e0bf2780c3251e01383e1978e0e9e6f35646b084489e6b31546ea8c569e6721e40c54f31904a06b40634eb79abe3ada797c28306a53cb66128c270ed61db46df4f2b8c1a1f9c77b4f298372031a793c0c710493a1e3778e869e4b209442d80c09e471efc46387c49e43090c444823e9d433a8420788249e3f2e0c5ca4f1d97d6374c5f64f1398ee3c4a78dc28b06953c6644583509e2f15bc4144f1585060d32770cee119013c4e7708c7e9de73bcc4164f118eb61d6441f4f0f894e121c7474f0d900a2042785c5d70b9e178476588289e131d444184f078892227c2254f039052057c78188269dff075c77f4f058fd2120c3a54f038aea15ba780c27d05f13bfe2fc882e9dfb13046bb84be9df720c43a688dd0ea135e66be8d7909793b963f38ee49df335fc6bd84bc9def3b243534ef58a42119276bc7f31dad3bce1168883045d3bc627e84f69ddf13f4280883e9ddb309416e8c269dd731ac1b48c6c9dd31e6c17c4ee78cca228c3314ee58c1a1a9a771c6bf107d3b8663d8dd718f93b7e31586990be217ba76ec48b0e953b6e29c85371b753b6673a87ba9daf122c2b24ec98d2a3b2276ac50109f63afc7498dbe9da716a446385ae9da320a43468e910fd63a4c2b58d731b7d3b3e6b58dbe9d9b1bac3574ecb9056054c7544ec98d2636ea763c4ef117213c2762c66b0cda20fa761cd691b7d3b0625f88b909793afe3ed87e3107d3af6302865a9d770ab444182ae9d3b1e1c74e889105f53ae635788d50d513ade6cf8dbe9d6b2a640bb8a9a9d6703e419381409d631974468865a9d3b1dfc3c38e9d105d3abe25e86531afa39ca756c18d10553aae4188e751c2d3aa60c4882a9b17362c6dd4ea78b9e16a2752c6991b753a8e6eb83849d4301a420888289d3f0a0c1448e1710653a7613e82fe9d3736fc73985ff0cc53a66031882c9d2f20bc15482b119da0b646de4e95877213fc2634e938d4e36443564e9190521fac2b24e8f9b8a14a423584649d1b03e41644e8b890e13ba744c6090d4d3a1e35788cf0d593a163ff87cd0f0a2032741cddb100a1e3c3f088109d0320cc3e587d91ced39fe2be8e729cfb16e42dd883e9cf7197c46686629cf31f441144e7790661f0c46b87be9ceb1c6c38e8dba9ce719bc3348dbe9ce320ac0ad8123031139be10a82110d4e)) (q (ReplayFast.packedGroup 6 0x308c6185137984230c289acc01182544ce6008c10a2632f3c6f3512f97562f02896cba9178144ae5d58bbea2532ea45df512797062e5a892cb5b16e1448e5ae8b70a2432d745b9511f9c5a2d1a701cac11c0544765618e02a2372a5c5555119952a2aaa88bca97155944565358a7e9fb73f6c52d4e259fb62962718ce311c4a2642718c98d1349392e6428e4a9c5f320c7254e39990a3222720cc831911444e8898a429be7444c5204fdba2263f6c5224e3d9c7a28aa889d1131be6390471c8e2f1c6227d2889ce3d145d444671e8a2c9c97321c7254ee198f23b82775cc691dd5443e6338eeaa0273194809510d98c6404a79acc3f1e69442e61e8f349fb330ec7ec4fd398723f6270ecc371c39379e5ee8de69c3f2f6c70f4f1d97b23c747e98be49e3b3c745f851099762441e5cd9105970e440e5bc910196c643fe5a68fcb9ffe2ce2716cb0d1c5938d65858e349c6f2c2471b4fd5960a38fa7ffce431ffe3f545818fcb16253f567ea8b209fff2cac5964e0395a6380a724cad11c91391e5678e469faf2b2c7224e43a1fa390c7eb8ac91ffe2b627ebcfd715cd43f655990fb953a43e654390f794e243d653090f3949638ae51b8e339bde289271dc9cb1f8537be7e88def1c7638cc4f689c91c5537be6f78a189fa326cc710c98d1341388e4908e229f9f247c7114e4b9c963f3c7108c909f9f3f3c64c4e4b9c963f447108c8e9fa33f3c64b4f359e6a314c7e88c489e6b3cd462e4fd99fb231447e88c469fb33cd462d4e1d9c3a313c7e88c449c3b3cd462c4de79bce3f4c5f44de79e3a2fd270fce1f1fa62f9a70fcf1d17e53f367e68fd317c53f3678e8bee9c5b38b47e68fcb16353f367ea8b289c5b2cac59a4e359c6a38b47e58b189c5b3f545934e3596562cca71bce371c6a3f2c58b4e359faa2c9271bcb2b166138fe71f8e371f962c5271bcfd5164538fe5958b2e9c07380c71f8fff15c138fe7eb8aee9c93392471f8fff15bd38fe7eb8aec9c8f391c71f8fff15b938fe7eb8aea9c8b391471f8fff15b538fe7eb8ae89c7b38f471f8e2f13e238da71ecdef14393f0e7e18e3d1c6a38b44f74fc39bde286a711ce231f863f3470f8de71c3a3f62878c29110620a24389882ea1df312c7f68c4ca1db1c5c237852920d543ae6e2811901ee039a874cdc70c5e181c2f750e79056044c6fa4fbf89f63efa7f8c82b0b9e3fc2872c7cf105e1f447f582b0a1c7370c039806700b93cbe419835f1e5d4386048814f035a048c0c94f3b9b8a3cea7b9c82f05b63dca786cdc703960a040e24ddb9bb63c3276fcdc71dbd437e3f388310fd61fb474688289d3f09f474f4f0382a63c0a86ec82905820b1c0b64ddd835a377286dc8330f9e1c543de4e619b8a3982734ce691065333e4128cd5199e031a86cc5df1bb61e643808810a1af0d4441950d586a620ca792cf251ea93cde79b88249d773aec4174f0f8e3a3c3a769ced31055434e1a88832a1a30d2c41950cf86a620ca866c2c91061432e2b68828a19315a441450c78a96209a862c549104d430e2a78826a18315ac41450bf8ace20a285ecdd10bc542ee114882ca173371c2f74dd59baa1e8285bc731105d42d63a68830a1671d5441850b18e9e20c26ebcdd70ff942be3a58830a15b1d4c41850ab9bb20e1a854c0a11045429e2d5882aa14b169c41550a39b96109a741c6f11d0542866e381c4a13f37241f1509d9ba61c2a84dc2a9105d42666e280e6a12f08ac4165095845a20b2849c23110594246117882ca11f3734252508d9b860172845c09b104542260528822a10f02744115085813e208a841c0a3104542066e0802aa0ff0ac4417507d855a20ba83dc2ab105d41e6157882ea0ef0b2c418507585a620c2839c2d1106141c61678830a0df375419f506d9b920162835cdc508c941a60b78828a0cf37440e0506582e220a2831c733105d418639a882ea0bf1cdc417505d9bb2203282dc7bf106541663e18832a0af376c40850558f7620ca829c5ad105541462a38826a09f1cb4417504d8f8a20ca825c7c1106541263de8832a08f02fc4125045817a2092821c34d106541060c7882aa07f0644415503d831a20aa81dc449104940e66e183f0a06f1134412503588862092819c44b104940c62228824a05f16bc415502d888e2092815c5a9105540a62d2882aa04f376c1c5501185be0b9441e4fdd8a021de42614df1905e1dfc7cd8f789c5f38bc6f889cf13a2271c4e2899f104603444d789b513463f744c48087131537c66f889af2022208c4cf89a31fba262403d898aa04b06b40c95023975a3d945d750219056169c45e85aaa03f023c0458db8a03b291c2818a48a0371bcc3138662a0330a1c6dc4eb39bb60e2a66bccd719a23aca80bc0c3104940566e0862907920eca706c4fb1c193f667ec89329be337c44dc4eeb9dd631c2809ceeb18dd40466f889ba9f9b3f344af4fc39f8625ba807c8270aee152a806cb5f040a2d82805ca990af62a6a804c3111fda09f41805007904e15d4238854ea00b1dfc32c50038b9e0efc27c50019b9e36f27ffcad71bfa2b527fecaa715522a6454d8a8d10fa2a127fdcb5f0ce22d827fcc56510513fde11f8863048d3fd6411809d10be026a7f9c5cf0b493fc621885a49fdf16d42d34fed8f2a0ca44184e1181f20b4272bce57104602147084feb83aa) (ReplayFast.packedGroup 6 0x3b02951c313105d4a860e6929f83ba428294eccff047236f294dc6071b754a666b984f0a52f0d5c1aa529588a6114441f5293905606640898eaca523044c947c31105f547ee73991fb1b7d4a3627d847f1c254a2e188882ea51339cc6df85f70cb14a1e41487e92361488e9118658a50b3fb432f5283881a15c2940c2071b7949fe1ba8354a4fb019c7754e0b89f611c4705889d098d49ee9349275218949e6183883ca41f20ac0d5920ea4ef098491552759aba359c818527389f636fa6afc6a7240a1ac46af8dbea4e313f4279526f8fd649b620686a6a4d730b46178eed182a306a934cd611ab240c2933cc1b18513a8e1b28ea2a4cb0d9c855526397422eda862c827218a22b48634f59905239cc7dd8f589c63267c71852618f9e209a92fc3bb210d388e23b88269f9f3f3c1dd8e22a4bb2cfc5a9525b948e143c5245259984a1dcc6134cd3a152334c8435257948e05245244d6b9ad620a292ac4091b75494e4188ded110a41ca928cc09183548966ff848b2449493e5378a76a49b20a423f84f71afa3c5a925c82908fe432c6be84f6a493032c412524783663ab2922d0c11ae63fe2921c14f02a236e2920c1a71d5948fe32f88cb0cc148f61e0865ea47720ac0cc81091d5948e64518e9aa46f35cc6c08efaa43f209c2ba921ea46b20c460b8eed226e307461691f2a4672bfc77f8b00a4631f9c1bd8830a2af2f4c8ab8bd49ad710143568d6b218147c616b91f0a45f1ac46af86a6a45b2a642c18a9aa45706740cb883ca453119c83552278fd610347ef8d732181489669e84f6a42f15cc90b5223913a195a910c3cb104946c6414857523613ece0cf8fb3104d487e413819f08e23ed290ec9c7138a036406f8dbca43741ac6dd52199af63ed290bc579107d48565d28bbaa4272eec5e55211905606cc907c11d1d5148361928302a417011c8b6520983be4282903cd411a7240c2902c5ff0d62366c3325203835a3b2a900ce731b7e47fe2ff8664a3fb094c12051fb8bee19526a1c4bf1a8613128fcc8ad098147de1338ff6a3eb389c6de51f3a27a3f4c770910d1c823c4c7174f719ee220aa8f8c2d5107947be69f8d49206147b60fc8ff69ee306647b851eb8bfe3b9a8f4c1531052474445391c0a3cf15dc6df51e5835a20928f1c4a7095636ea8f0ca771519477e3378d1f1a423b9c1e1865f0f360c0c3c38fbca3bb0c9c8e351db87963d2a761c825081a1ab47498ec3207547662bb90c0a3af15dc20290c0a3ab209437c8825081a0f2c81a51d38772194c6a584c0a3a320a423f8575219540de81b88a52059473e3288d450cb1473608991cb86220bea8e0c153238220a28e4c4092071471e08e82f8a38b047419782f8a38720ac0cb81a52081470623f8f02a37f20a4245840d0fe63fe26cacdbf1b3a36548274f9b9f3620b26b1d0511ac63ed28dec82f22f646328ddc82f08ee1e0c8305181a30220a28dcc5b51ea546de03f80831b7146d62da91950b6146ce6dd919f1bd146c624190caa35f16d48d6c4a90b6145ce1af9172a35704347a351a99fda0c9432d51a7a1e246728d2c0e301c220f28d1c4b7022640a28d0c7931bfd467e25a84b31b75467625b82faa337043c6dc51998be617ec85c51978f1a14042794f419e8220c27d8c65b0cbe363c7d85195896212bc6dd51939ad235ac85e5191876e37a28c7cdbf1ce61804332518d905e417c83085f708ea36fa8c5d0611b323de270dc475218945d641691751c35462638787111b75461e2fa90b8a30b04742da84ad205d460e1879170a30310042bb8f17116e43028bfcf9b06be412a8bec08522c145ee3ae875f1b7d45e6878827d051620bc8bbc7cf209145d60318822a14f37f40d590a6a2e73e6c824517185f621cc1815019850a40628b7c1c9214145b60178083021642028b5c15902ae36e28b4c1cd2141459e0a181451b7945961af8354a2c719243268f78a2c306ac0cc810903253e6e7cd8369105d457e3868e5922bb0c3c417515b8062047c8405159885240e28abc25d1059455638a87171b75454e28e8826a2a31c5430290b89d0b20ac25485b520a53e96187827d1f4937663718dd90b763a12844c82321122164842514f80c242a28a6cc0718313f365fd8bd71f99452e5c48ba2a2932e245ce514796ca2dea8a2cfff169d450e59d8b4e9fab2cec5aa4fd79fae3f528a0ca9f15693e5e54f8abaa1eb43cc54450fd94e62a22721ca73151d38ae7158a629bdf37bc51f4e3f944e28fa722cdef1471440e5138a38a213441c8848bc4a20f44148838bb4a20b44048828b9ea20344048818b8aa20343fc8808b7ca1ff3f2c87f8b669f973ffc7e58b509fff3ffc7228e3f1c862c1a7ffcfff1679391687d8e4521fa2b3287dd0f921f62ada87cd0f721f22a8287bd0f321ee2a2a879d0f321ea29d276ac4fd09fe3b52879ce2b21e62992715ce331c56293a719cdef1c6628ea6efcdc31966393c6ef4def9c7637bc5144fef823a20ac0908fee997732f465d882300f23e5a89fc6fb04e13bae6e1807d00be054402e4fc1841a19dc33e820b1f813bd625987111b8a121c2378ef49e7b371438b85371e7938863fc83f89fa309d41394fc386fa03c2718ce31136a3f0c7e889cc9c7738c471d8e21136d3cd679a8eeaa217442c775510f9e6a443a89ed10b221d44ee6108c32a273))) (q (q (ReplayFast.packedGroup 6 0x4f4e7ba8830a7874f0c4164fc39f8604aa9e8c825202e215c79353cf976e4f3698f8bc71e394f2e3b78c26a4e713fc93953c9864e20c29e3c52f0a5a36ea9e2cd7f1b7d4f0e5d68239175d4f062e58824a4272e949098e1ea77f07dc5a553bd96be19c45b053bb96be221c5b053b9905612a42e490529ecf18b47b353b78de64ed61e5865ea3ff1bac8ff53b3904a1bcc81a53b1a18222cc86453af90620b6c07a9252a61b4c344114fad917e3eb29d6d1f101ae03747c353ab90522a0c8058eb5951a2a8a71dc823133e38ea7b5cf6b1d6a20f2866d0cd19f641ca9d4c8270aea43129d3c829207649147614ed79dae20a2748c829081614d474853a58d161a3c6dd53a38d1e102c81c53a1842e072494f539f905e1f3c97e539d824a32b40189394a73720ac4058dbb1db610cc814539987863dda808c0cd019e404472e5279861a49e27fecaa91ffa2a0c546503fa07e21847544f079e0e20929cbc1c903dd4e566dc8f8521014e4e25590149d4f3a9c415539195324c4454d4ecfa48a430476786aaa68b39d49a2538f80e601d46dc536785ba0bc44188dbd0ed64d9a9c6cbbb185a4e2e5e58c1d1c3e4e2698e8c0ca70f16dc3bd905ca12b220484a538590620c9c839538385d61d844185381886a10cc6dd537f905a074c93052b7a56e3b9a823d04510be411a9becea10d4d4dae415843526d54dee2da9050a6f31bac35353778a624dd63f587c6a4c320b48498859212d4dce416937303aa49844175373905a0964849536b9a2e344c9b5882a9ff3172c7fc5371906242cc45a90b0a6df01047924e999d32208a9b6d2cf1b9236f29b5c5b5232a42929b4c5310fd21f1a9b3cdc91b7d4d9630490b8a6c71f3c3e353618dd63d2a9aec43724924d729afc71526bd4d6e304935aa6bf18ac8c3535d904600d412c9082a6b7182c86653599ac64b3a9abc82b0a4a16d4810535587763b029a9c7931c2d3e463758f90a58720bc6dd915525854d466dd8e750c124d3e31590b8a6874d0c415534d9bfa432a99fd33f104d4d2e25484c4a69310c441253478e1a4d163f387c6a49310c492488229dbf17ec76f53438b923a129a0c82701d603a482887cf105d4cfe2928fc6a67b10d4752533b9ff62da299cc253042a09028e7c659239e366c6df51c98856472299bc83324621a3482552e5a5ca05544144cdfa10e337c84253359056021494952718b8e49c273cc7cf1cf2075441753339bca122c6f65331879640b2997c0cd019e20f2996ccff1b794cae187882f08ee1e0c25f53298b9e46ba78ac83306be3c5276cc8330fd23b6271dce311c764b244d753279ca247f2992c42d09623f361e39190a5371e4c745929b1d613a9e2188ea6a2633bfc97390b8a46b1e34336923e9c8b380451a8fcf133e391480e8f5ca1df43bc91a51f3a1de47ca885d0ef2215455e8ab9130a5bf4b7c8ab8fcc9c3b43bc70e4f1da2ae3c72888ce0122213f5e9198fd69fff38049198fcf1ffe2d5271bd2331c6d43e67008fcf21f22aea71ad2331c69447e919911e9be738046f94e3d9c0238f26f7cfcf1c0237ba889ce01222544067e792331c0244045ce4fcb9c0248cc7e78fcaa28b3f3c7009233228943d67008fcf21e943de7008fcf21ed44167e792331c02441287fcfcf1c0248cc87f8b7aa6473f3c7008e44a1f738047e790faa6433f3c70090f9156938ae7008fcf1c5538ce7008fcf1c6538ee7008fcf1c7538c67008fcf1c6143ce7008fcf21e62a3a88ace25222944f6877913c9e6b43bc79a510fa1de443a7ecd0ef1fb13f4e8778fd2a26b4b7c89a5133a5be44ca70fd1571c3d379e8ab8bd11bcd4c7e96f8bfca63b4b7c5ff4eff9dfe20b298dc379064609ac0dd9026a633045c08d8db89fe73fcc415531784fa20c298ac123024a36e2989cffd14da29da988c5870b0636fa987c79505f14c36841885121514c2e4128079202d4c2626388af09814c1e197811f05f14c161e587930cb54c0e41985310fd64152980c7eb080a1aaa97fc82d04a63bca97ec70d22f6418297dc82b023a06ac81f52f9984a4b3c61352f7905606b403b9040a5eb3f3c7008e33203a3d72979c31902264bc617d889105f94bbe31892ed8dd61b7a975d00d16a62cdc59f52e9a17e22fc7fc52e78c4a18a46dd52e58a3e209a7edc76105da20c296ec5b5104d4b8e37d86eb1e4138967008e2525c628d497092dd1fb54b8e6f98fdaa5c3495c51152df97ee43c45fc4e019c02209a919d2331059455e8ab8822a5bb38f4889523b905601dc0d9923aa5b7044c1928304a5b310bc1e29190a5af0c9486652d5833e388c82852d3810a47f2968c1112569363e6c78d9b0d5d4b3e3b987711b7d3dc641580771ee14b3621783c51bd14b2e2f885fd21714b264e380d113894b1e02186f31049367641785f70cb2367482752c584a60922961c5f51ef134b66a78d2d1b754b06215842f1b754afe6cd8d8f0d514af67bb904ea3af475c41452bb808a4ad26c6cd971b1a1ac295cc7eb0fee433a95bcd9b1b1e1ac295ac02f21014ace69e8d4720614ac623584bea07740ec69d9034a31b20bc6df918d0bee367432c51d9905210048ec52af9ebe00f484052ad905e209c6908d2508ea46346c08fb4a5570c9c1824e1b904e15d470d52a9904e15d423a8fb4a54f18343ab52a38f024a8a952c77f08ee) (ReplayFast.packedGroup 6 0x5ec54d54d7835a044c0cc80770325535697288c72915534e418860326e2367c7ab54d184ce01e41214e33a88620944d892c91c65533e35588d30d51533695182fca9970a0c8c154c99b764e9485c54c79c76510e4c493d91315520e53c8a8d29054b969729443105553161e586f90ccd530e98f8b56a9830d7c1418f1510f6433a9a7c68b269d52fe1298079048952f629085231b7552ee14191cca97320ac9729042a5b318b496c54b7822652d618c82fca34b4cbc8d2902c9f833f0477350ad9e12233c85654b3a4f20c0aa58c25f049a090aa1cc115021e398a8dfc8290bae46fa724c82f1b7a074c74b51079046032ca4d4fcf9056149481052339c8e2a8c55c4e0181d2426a670d0bb19c2424a78ed1131e3a38049198fcf220e2f22723d1131c8d4b7e88992de9c07444c88d8a931c062a9c88f8abd224a392478f931f22522d5c9eb8b6d226e2e04a1c91f29faf444c7eb54afa226392288ed113223952b68898e029f97444c7e55145a226451287fd11321fd52ae417835f04fe41faa54ce99207214ac4135285864a4a12a53c3cd008e4b1c32f54a5905606ac75454a3811e010c84054a1810a208aa4fc6f31f6152761ae90aaa937208c0199088a93312148765497a16e462c6c08dbea6eb1a349ba5495865e3ce2a49c833101652463469054a49f2a9c7fe900b249d4d367568f3326993f6e4198531100e1f948255383a7063f6c6de53e987864fa2988d311104d523e240850509ed523618c811305f5522e41592fb10c2483a926c829249a229c9255489905217249e38dbb090a3c5aa43ca470a2a2922916d22d104d3eae1e585cf1f5552165af867d16c1520e5528a6d21f95206951830f209d4db67ed936ca78b350c9e284c4a3ab47542eb8824a8ff18c41e4865aa8fb20c485788d9216946e628b882b0b924d0c45591b8a8f732dc6588e62a503175c2458570a6cf3094613876d26cd37865af8b611bc24a02a3cd20d10e23d42a3bc4c7113a1312a3ac479104d519e730946720d551ce2ff9272a8e3121c755546f878613fc279532990161494994536da7064db2673d2f7104941a641481ad20d2339c7e4546d80ee2092676cced20fd51ae9609469881240d288bc3c5222d4b5e96b8830a8cf20c46f292d6a8cb13ec26154519a2a3464253846d090a51429b4c80b26d1518e03293d0a8c35094829545f8b661704829545d8a5214ac6dd4f7f96be3dfc5b0545b88e215d427d908ea8b31224835545790661a5c82a5455904a099c022908101323812889cac7284a2b1289ad1352226514c51e5113a2262952a29ca47149221dc51a5367984a4d9c6135451a2aa486aa27c21123f9513682788d91ef150ee2e485d7287620aaa25c45508b636faa24c0851e41511e206903a99f3092412b824d107933d667a8cf9212133f667f8cfd212142860ec90a09e37145c2928527105220cc1ba82111e35511630781dd0cb53a3641883751d194836145920ca577045495d538fa71e377a85bc82f216e232483054438a4e209aa20c429085a36eaa1fc6d9048150f637d86f9047e50ee0488824a8732e446168ba5183a2eec9fc9388a86f20ac04281991e6720ac7998eaca407480c415543590521fa428e91b123ce432aa19c3cb222d50c66fe81ab21813b8e35b8ee2a22f175c6ff511ba236445c54c8a9b15222a1443e8a82a85f3e0c868542d905e1f3c7bc542b904e1f3c6b14e3782a64bda98ec08527b24292958d2b51b8242046dd83bb25614f8e9f1882ea2af455c98e4de79bce4c72899cde72265391e7238e369be737cc52a5135a226295a98ed31d226938b698e8c0ea2133c745d98bc8a5bf4b7c9198fcf1c02442271ace35246638b45a454299c6a2d1298fce3516853c7678e931e9c3f2f3470f53ef81264fbaa13c7f706f620a2a12c5bd104d3656413882f08ee1e0c6b184c51f6a352c6be8d94a7db34849f654239046032c9c79082a5fb4bf441751e9a5ca47a2950c20f25414dce7cd9372a66f0dd499b532b86324caa96cc4ab25b1388e0cc819f1c46131295dc075257550863cd8793262e0c0aa0fc199033e388c25f5227a44e20a2a0ec281254146ee18791baa83746e441551518d264542a0ccfed0605384641883751c21377e6568ddea7ab010c9ea53a185264e828e4c68f23914d7e34c935ea7270edc9c9536785e64d9a81fd03f10554b4604092d0a82f146c1f983fd20715056290846b095e41aa8acc52307f60fcc8ac5413a5ca12b42cb8ea89c7f444471f514fa29e208a80bc82500ca405aa08cdc51b71396e72d8828a81f37f40d692e9a5d220a2a06c1ad105141363f3904ca8171bec37c86eb104a024412254098fd6412aa03c28d051e36e2a02c5252091500e2359050a8030eec95253ff8fce39da9fec30f05f54fee146929ea7f32f2c70f53f7879613ba9f6d3ed105d4fd60239080a7e70eec84153f1890a4faa9f7c0951b714fb68bd8475216d4fae237906aa16320c43ae860321614fa627f84f49cb706b472d53e79a8e34ec27c50d58fe6435441853e588f648a29f1d07b20fe11e418984bea7c3054c93f508ba10621848454fad904e3eb482853df904e16f423b8fad25a943563fb87eb21aa09fc41953dd84ce09229edc089011a36e29ecc08710453d56412901710aa3d529ebd15722654f5603a810b2569)) (q (ReplayFast.packedGroup 6 0x38baac7c8310916563aad5c5190a36538a85ac481216956a641585170b9240baad3c60328f934ee69d8dbeab4b3c5c45391d0ab47271ca2589c4ab43224c821555383320424aa9559f9c62440aacecb572b372db4a88559997324522acbc24f2a0956567318e66ab274b048ea5591a11220b2ac7c8310fe61834a3e558d856641f2aafc0c9019a032caaf5127834247c29b6cc2526da309a6a3ca471a8e292271ac475211d4a7e10d929ea8ab020ca2a538f996632d49c754519a3a14cca28539d996232bc9ce511da23a38d2a56d4ad1c69447e88e911e9c7352b488f4ee19dc238e2720cee11c815436a8691269faf54345c95511aa1a2e426f9cdf32a2144d689a9510a95f2afca57550f94a6543a9f1d55527c555deabb8832a85f50bc4194ff39fe620aaa06c5252819535e0a994d6a9835304419532988624ca271bce3710554fb669293eca263346c68e9130a58f09f4086831125553ebe3888fae998b331437d92c71e414f9625393e4a37346e441552a185024a82992c62926493866a3a8e18aad355a47eb558b904a1be41e594c51f5656267be8e72ab0f0844a5f530b904a4cbc985536f904a032c9b7548f8b82523aac2c3bf2059560e2448ff8aa97271c4e2954b24395606108825304813fe6414840d1ff155fea12819921494c869908fd6aa6f54dc612556390521fcc2e49562aafb1724abdc5170b61336e7e48cdb20c9415e3f79056aaf32a8c7cb555daaba520a723cb99174143e687c8e46aaef0d7c7279506aaeb20a42448519219155ce6998dbaaae3094c7288240aadf35fc85a556d9eba390aab5c6eb28fd55a65369320aacf1024783556590521fcc20685d72ac7122c9745263a4c6387aa89cb6b2a25558641180370b6a42140cc9052a1df4e24877555f819e20bc13f8e3b1d2d5576aa68aa2aab709540f755599ce64edaaabc9c701a62712a9ec9c7138a54f490e5555905e41fc435907aaaa706cc0c955519d8a197aaa7d181236236faaa6d00b150945068a08fd6aa97373ca25551995322a6c0bd9518aa9306e4822500195322a6c9c8817d02f64002726ca99153605f40bd8e4c9e3b38b460e51419e2645027d7c5191f5d52165af8b61290a3c7299dd33b2a2537d641580851be94f065a9953eaa8f551c03c93c0aa8f4f640429028aa8b036c9d65543957a52ba9c1cc252706309aaa0ca512a1d54fe5b49512aa7b3734a25553b9c1245eaa9cd1031eb954de89f8c26a71b2db4894950d27ae2e4489b8ba5271954d67ae8a78a7ef173c9fb4f139eba43f2809d0131e2554ce5a08b52aa632e848f9cb692a262e32784d17b1e114e369c691f2aa5f2ae47234fd19eba29e454650fba1f63f5a89fc2f105e636f2681c5c9251934266129501184d403627d847309853ebe24493eaa2b7010c03a915a9f533ea47d751478b6a209a7f9c5cf1fe623048155145a28a3f2c8a3900d166d34466888d0903e6340c19b913f1fa20ce2a96d22522f554ae8a19146aa53146428d8dbaa08f411c412552790660844a6054f3953253cc54d50578ba2415aa06c82b25ca1474a068ea8aa4b4b9475453b9905614c49dc5523835a024475450ff890a41aa83ed07f20fa3e6c87f55218fba20faa8fc0912405547697281532149545e51a9516aa3737ac8685517a646545a97dd42525f55466a798dbcaa2f40747ae55158dfa415aa84c82f1a42349423a92fc9a8f141c2848dbe9a7734ec6a384f2a53335f494c550baa1636fa94bc36d252d3d7e7af95089fff45148a34e038cc22284332543d8dd650f278ec6771b7d49064158195248153c62bb8575242e19d46df510da21a3c4a869c83306ae0db48694e3b86ae0d6c41e5443a88638eaa7ad4f529e2510c78e52dfa9ea510ca7892dea9ef53d4a7b8e029c8b510ca788e44a5eb53c4a2192f4a1df53dc87751f3a9ee47ca8a3d4f5228d444ea78944322263ffa87cd44329e243e2893d4f5224d3c7ea7a8f1e9bdf510c6f75101a9ea510ca78911322014516a2194f1228943d6a2194f121e943dea2194f121ed4416a7a94f12886444c8825323a8864c8a87dd44329e243ea990d44329e24c82715d44329e238aa718d4431c613d76a788f5ca1e753c4a2190f2a22b53c488a4e25a9e238945358a809dc353dc7704f13a9ee3c4aa89d4f516fd5446a788a68aa1f53c4533550da9ea2e02a85c601231e22843304e7f8c1a42ca7d7cfaf1cfe3b12a84c03b2101541e41990cf10f6410aa82c24110ca091aa81c267012208fa856c83109021d7c85651e78aea479a84cc0e9213143fea3a9050a03f407c11f4fcba9e253d4a218fcb228e4eec87f517da48645f2a80d3831b964b3a833c50320cd53fe237942c9f630f2c7be8fb09f2f3e5c723540590661f3ca0254fd877236faa7dc2a3054a42eaa7ccf7d293d4eee9dd8b4aa9ef53dc4188c730fea31d2a7bcc73284e31d2a7acb75105a08545bb4ffd95263ff290ccde5284e1d24929517386be20cc7cd917311ba412a6c0cd81243153ce2bd817d105153c652e92e514bd53be18c9170a62720a45428a91262553b6419835f0422410aa75c08504aa0902a74c83304223c52a73c5cf104953969c48c1ca9c718bc3188dbaa9c3034422f54dd84b25372714c82f03aa38a28cdc1152335537e8a08fd6a9bb00d40f754dba0324c5417d54d99532) (ReplayFast.packedGroup 6 0x47d65d793c323e93e7641283c5085a3e72b6ac5250f9e4162b69c82f1d3201847c3907cada3138490d4f3d88da3cf426584c4aa8b0894113907ea65b0a84076829f24c2338499653ada75a551406a8f86ad9f526c8a78f86ad9b45a498a56cba03245a2b64c131025e421ab63c0c9229d4b6e13e92daad8b33f467a9070ad8720b4129805f21755b060e390a0ad7f101435456bd835a490c75456bb9dfe4242815d02b118240a2b59d6b310655ae681a80d1089d5ade41784770f9e462ab5ac83310161a34b59d40911b64c0ab58d15510655abe29296ad8f9e416ab55c30f050645c2b54c8270a4a209c23b85b52855438e02f90e2ad4f1bac3f3860d0d1a48ba99fce99267d5a9623b87cf20c1366e462855f1f6936466c88d9b0cb95a8e95182faad433e6c3e79506ad3f4074aa0569d895a0beaaacc6272ab154e651a8a23203a54e29adc31d06464cbab4dc32705164e04b4d935b26bd5a6e21a8ea5086645544558e6526c6209ab4cc7cf104d5a5e5d78bad0b7216ecb4ac6b90d8220fa9b2c5f526c95a4e96c8f0f1b755a4697281531ced53163c994c4ad1f20cc28e87e91ced33964188ce51b795a36418879328f9398629b8e60ad1720ac2928e84aabb55744135689acba54bab43c6eb1e895a163758ee4a6fb4df47934ebd8dd63af2b41cbb927995a0672e83bb210559fe74c92dd20a14d8e2929362acfb4e3c411567b8dde3a22b38d671104d3de677f81cd1ef21dfc4175679879a196ab3bc435086643a2a16c477285943a673a8dbb1d4a43a2b3ac06126194d4634693509c03380441756738f9e45543e356718a4a16d47e3566f80be4c329a3c7cf268d59b62928dbb22aa11bc90d53478d1a4d1ab35c8290b964ba2b34c4872435599e6b18d811b7d425e40595069bc7096c9325635ac6a19fc6f15319a6324fd284ac82d212a425ab32ca7726262a4c927558f90621e4cac756639b764b048c85661904648ac844565f8df61bbc122565da98e444451e954114f243ccaae8826acb70a3c14691b6ac8730b47e99642acb312a470555c184a65702b2bc5232071595625b82f8a44f20a42e59226aca70c2c17e5651a35620c27cbd0f71f2d593ead794aeac9b2a149905549904a019caa4564ba94636e2b24c82513624b24991564784fa0c9c1805645966e576ab21d10f221a39028c3c607230d575e37795d6ac833a842209044ac7f14c482a549390661f9ca495153a5ca52948a98828a7df20ac9f79243294958f630686f90cb5499618d9264ac771fa42008570ac7318bc9c052db86224b6ab1bd3d9010a3b4ab1ad2170d02378aabdc4312af533967c381db20e933ae08e82fc99df33bc83d8ceb19ca0502674c60f1d1933b6676909a99df33bc6748140a8b339d4a2c563384ca0dcc75956319d26479ab17c0752101407e731901eaaf7172cabd5625984e1c7cb124edba2aa3b6c824562d9e3e44a281dd03b1d85459e0869167028158ae95d8db8a90f46dc120525ba4b6521c6df56298b6a11dc2625627a98e581ab12cc271a121c8c6a1562389fe130ab10d2a306053fe641493c71ff140ce81988a920615026419853128114e1641880f92709587e08e8304ac3b4f34a988bb6a1bf183c86f55d9823a57648c2561ba36e095412452679062305c7769266ac2f10c4b0b54038a42500ab0cd2a30605585e28b85cb230957e608f95f89dfb16d477e5615a5c25502b09c5bf20a5584661a8fd2a7974f2c612560f86e20dac7c9560da40e4acc261560b88121a9aa9dc7590eb654eaa5ac10d296958262da94bd21493ad653b8eb52a5d581e71f901d2a8158162e58df6ac0739d49b256018c1e1a9aa31c8250192518aaffc7830605494e41880f305b6494a914c47d245157f625682f8abf70cbc98395f905f1407e133901eabf304646dc55f784be3e4aafac283060557c629285b52be156be5368a772b5e209aaf9d04b11ba412280bc8250192405aaf8d0a51152414aaf7caa3295d560e41487f32b05567698f959cabdb103486055c58c4e20a428b95c4abd7208c4cf8e32abd3369c90b55e796da5432af2d4df2016209aaf1c82721ea402ca6f55e18dae1b5481455df85064ff2aeec0772525576e5a58ffb2a5553c633994f0ab5b208c2e494252b5a576645590529eff0954a824de19bc2372c7bf53ab94ee4eaaaebc40d0d59565e7289596abab43c482d4e4b850a0bea910d22127653b867708e4aaba71ab446586aaaba337acaa94f5b90163d6aaddce732b75562641285cf0c4e209421886f3276e0f2cac455cf9052172428b95a49f4f20941e586f92b9247547d39440ab9b101c81a51db8df2476a982c60d0df24c12aa6d32f2b213e5e7cb954d21f1572ea57911cab93173c259919f288251a2aadc0372ab5571e8cd82faaa1739cca8555c58de6172c8c095c49eb710c47ad55c59ce6463c1e08e7aab872edc70f555380ee554aa7cc8250b9e1bcca7c55c180f24f72a1bc82b022650daadfd42916ad56f65dc8e1eab171834ac550e382b2438aaddc3c30cc156e60d1949cab4b20a423f85752b4956de7399201078648faadacd7d1b7d486e8cf921aab67229c78b55b18c0a5222ad7ce432ab9386e9548e1b284a3a647fa4dffa33e37fc6dd55ada84a0664ad44dff879217246ff4e2f8a2e479c2a84e7f90621f9c73f4e419c82)))) (q (q (q (ReplayFast.packedGroup 6 0x402437586272b6d492e4148cd510620a2cb8f859b27b216542cf8113249a513c9718433086a189c8aa95b724961014017962f079a209c75885772b61492e92688292b6e10149258deb104e371c2bb9488a4974934adb8d1f1e32509c925882699ab4f644118cd51066513c66a883310465c7c2cd85950b3e10c42198435104a535c4148ed7080a5744a968cd5297620caa96d52d105d334e9d29364aa5b1fcc24587932a5a4a9a66ac82304a633544178cd32d360a0c18881131cc2056c84c80e91bca3aec15b93529cc34f6441181992d3633544178cd32936166c2c7859f0226398477f81cd104e558c6e0944f249210cc9a855639c9e36e46f58ddf03263dec75081672ac53986417828306be0c443f3909b2aaa51d4730913f005e393c996513f905e0a0c9ec908719be5b4c89f944f26e218249c04ccd9cea524a66ad69b10464f64a27859b0b464d1c413569b8b36168cb4d87e719a6208c2cd93d90b46524ca2b91fcad3720bc386969b20b1334e18881131cb149262438e8ea9374f6441180330332526c9248253104e334c74c8cd5199a441c412859b0b1e168c08992d3289e4b4410a8e51106637149a09441027a436c9455729a0324a42b93c83304223c564198deb1e294dde8aa87cf20b1492e92591d7240141be7398ee6ae3f044cb8f883120de0c44b23569984a659d2b6ccf732db15c967cd835f281141be416906f0dae08549698822a7d720cc6f595a0ad371f3c41351618efe50b2837d06f10665c7c41881131e9141be417906f22c208449698822a2c34584414971f1062166c2c7859f0b4610cc21a969b22aa209c3e7967327d611bcb92569bad3603e441484351d4a10cc8aa969911564ddab92c5591f6941be41791611052168cb595161ae3e20c42cd85a3022645840a98833104e41bc963882f0f9e20b47a3815310664f6434b91fd104541be21a8433104e20cc83788310622591a837c82f22aa1f3c82c506d8622591a8b0d3d922c2208a66bc145007e032c0198cd720d95c7e9ec971f20de054c8b08822ae470c84196883caba343c48c49291105d41be83793d92e3e10c4411944f105941be83788231052167c9ec971f104a209c4178faf27aa57446e39381289e20b2837d06f2e3d5c863378e7aa0df0a0c188811305f55c769bf8e5cae3f044c419971f105e0c4472c971d1066166c2d187e728ae20b4969882299ef33dc837571f90661c342cd85a31066209c3e79058ae3b166c2198833086a39d4a49523d8cde48f2b8dc2112d415c6641190a921060eeca0f571790620dd413f93ae9bd30ed41de8de89cf312a441385b5061e4a8c41796a908ee49cc26253dd81224f72a16d42d105d41363f3904d11864152b8ac1fd2e29336602f8cd904b239e2b8ac1f920895c3e9e69599ab322ee2b89d2e5207d5c36b8686dd27255c46b56882eae1b5c3434686eb2e2218c468b8d150dbe4b046988d35104a1e4c375868d0dbe4f64415860d0cce196c33786692e2643c48e28fbf2d4e36fab89c82b0fce1a34b89811d242247148a9970eae273efcb538dbeae231b349c9570f868e4152977c3c91e955c3621a970d202a202c346843525de18c430686eb0c8234ac3c98666ae1b345c689919eae171494413519189624642ad0c8332b423e82b6cc82f1b7a3e1cb6c5709a32a12fab83c32705160c02b82c28f05f15c0e10895c09d170f2c3c98e8aae0306e40248140a4630dd491856ff905e0c447b9567590463974b3a8dbcadfb0fcc1fd9038adf70c8c8f85427a84e1fd441856f99a4e349496495a310495bde7398e7aadeb1bec0fc8eb0a3cb0f341e591e520895a1675096849be737cc52391351c7a288c43a8a48a9c32094a708822a18f12b409456cf85b65b3aab9c4eb2ae548c69188832acc73d9cb314f979f2e209ab34cd152cd156b6ad6882aa1f338ac87c565d84ce1bec3068eb0ad7b5af44154e2b9c56597298cccb12631516668a9458ac9757e4b2556899c565a22addcd212b75580e68d9602ab93572441250cb906608448684f898dd63e2299fd2dd267d5a96b52882e9e0b3c1441851878e1e461a9b2c70f26c952e628e8517297157c6af8882aac0b581441255b984b656e282bc79120ad34467f68d109e3320cc78c90d0a0b320cc82c88d520914ec69d88828a05740ac4154f239e4620ca871c21921c539862598e609bc7068c6f155b3905256cc86556419bfa5902819d03310494a7e149929ea3eb47d45d6504da09a20ca93acf7d24ea16342cc90c6ade71b8484e50ef905e301487750a78776421a907c82b2486483a9a4c1b92692429ab78d1db106140263c990091061517ea2f882aaddf0be443883029f4720bc38687cf237939967328fa2addb387c5dc8b85229137563c58dd49e9f0c3ca6d55f3906657cc824883121e23d3a7a3c8332be6412441890f11e8d5bae386904cadd34444b03969f144628f451a832f29695b9e9728e650f624342b72d5f91e915b8e2da8826a7cf4f9c6df563fac7e20cab70cd8d1b7d5826b04882aa4db1fcc93656df9b9a408a99bd2731c2548c6918933711b64152b6ed31505f15b6eaf98832a24f1f9c358521b88f611a490d5075906241d44379070ad9f208c16c8e5d2d9e068c89355738b8213a4aa84d6d9ada55ca7c4c6fb0df23e2412256d983a65552b6bceff2175) (ReplayFast.packedGroup 6 0x3e9441857a590661a54b5957a38fce5ababd0c77f23f54a767b28dc92539451ea3a9147098d4dc69b884c2af3f1f3cad0579d9ce639ec3c983c3231d5c1e0869706af3744d4a639110af3318d4321865eaf0f4e740188255079a5e1c0f75797a032472aab3d56710495e5641880f505b637b29f4d46f11664fa2bc9cd171a261dfc1db9708af2350942da9040af1f509c3f38f18af1b099c048821104915e2e2428e8ea62334a49884d9b9066209c28e8d9b20b53ace0d6832504de0de47595651857a3f22ba5c28b2e95590e9c49642aa2b173c40487ef2a29594e18f9652aa2b1e44a8a57758796175cbba55ed8fd657b272cc10d21e23964188882f0e1a5942bc4c25529a15e1e338865eaf0b044c7995783946a4074bb75781acca550a851c45321455dfe5369664acf30f340fe8eb0a8e320c4a3890e8aee72094bb99679208d399e8b58e66aefb0c74191883cadfb1a6cb7e5517aa2e43f2a7fd4ff105d5b7eb6f91f49c8b26c4412882325923912bbdc60d0f2651fab4ad69517594de63069378aef320c40ed82d920e9448e1299486a243448489193bb16ad4cc69988824ab4f20c43f995a72e99531630694c4a8671e4ca195777865e0be2881d4c722055dd620686f9089d5dce0248267208d4e3698f912516ae3c7c9c65005905e17dc3ae905eae575cac802577190522a140a98a6d155e3ad26abc82b1562355ca97576f947a5502ae6c825288257346dd501faa8652bc6ab8aaea0bf417c417521b9a2a346468e85372435540ea81821b203d359e7f6972ca35b17248d6508d80be42326aecd5d1ace3c1a7a0cd711afe3d02bb6c27f27c15dae0d281af10795136a26882e9eb7189c7ad57699bb23b127a9c82b0b9e3d4aa8fd51f10555d9e37586050d4d3c5e2eb840d1e2d5d962eb840d25d15d8e5488aa6aec3171c2ef883ea8b711fca2d53c196963fec9e0575f9066054cba54df7904a175c6fb575da94220aabadcf8323895d668bd8756aeaf0cbca5a5585a1e23fb415c90b29cf34a8c41396b71cf154ee412917b2a765612baad4270d4d5d4e0428822ae430f04b90504da09a20ca69fcd3f0cc95d4619282f8ae9f10343778e92ae9b36fc8f384050ae1491641485cb081a4912b05c68f2c154a0e2e59282ae9720cc1ba8f1899a7209c2928fb4ab2b56544194f679b763d9c6695749975a08cc5d750638bee36fa82fd05f1162418aba3c47709915d167c18e61a1e220cca49880b0d1a3982ba1ca6d1f2d40de81b8824ad2b5a545d75741a9b2552aa7cc3cb29f15cfe38d860722615cf67f68300ae7716d441357399f360d7c82c5737810a208ab9ace75209943e6536901d21f1500ea018826ae67183c83a504f8efe413ab98c5b52549404680882e105ce4cba69dcfab1a755cbe41285cf086248826b9d4e30dd6196a6b7cd6f1ae55cb625682f8ae5723243294d739ae63ed2816cf7d205a35246df50ffa3c643fa945c4772e114d06a4988309cc345e441854f3a9e63982968c27d0601590e60e91392c854dc645d84bca92320cc839942729214cb637d86f304893dce7b996d9198259d289fc62f1d79492641286f92c0942fe08990089e2f3c5cb7390beaac70474a4a51658422459284cd117105157d618795f49cc3402c9c888291b9253646de53dd9ca2093c9ee569b9a263d9c8c84e5f877e13fc72f5633835e0cacb19552da67220b2ae8c6f90c1a48bc3538e7308124b9ca6250b58eda42d28dfd2e502a646fa76bc3cd008a4d8298cc08100624c62b3dc40d0fe659ea818c82507961be42eb840d20614d3e6f583549b231a348264fa784d64cba6abc1532757209c53693aaa157067485554c99b761814a64524da5ca149473352db905212142e491e72b6534de8118dc923e94fc66fe85c91d593dee9518fed06013356b8f859b27b216542cf811319aa20c47bd883327e2370421684351a6e34c441288230332526c41487eb25b63dec9ec93f11b8210d4216882510460664a4d88290b464ce4b5952db905e4b6c804924d247e492c413549ba1c24c9a9f8cf7b0b36168c9f8882929365acc6ab9377104d526e089971f105e335441892db20123dec41993f12936166c2c793d90b2a167c4118de31f4e208c129882f04fa0c447b996751982074c72496d306ca4c349ad83009f4f20a43f588251f4e0f2c37c840d0c0a1a4c27986b32182209c9598d9123cd4fc67bd8cd52936166c2c793d90b464fc42188433104a208c129934f26ee209a9a7c8231062044c417831104fa3dccb3a8cc103a65b64b69836706ca4c349ad8300a7e33dec66a88310b36168c41393f1104606649ec811308522094870944929124c9a9f8d377105e0c4413e811305f5522601792b5015e42229bbd377106550168aa94049ef73dec9ec882329ae2094218944e9ef74f647bd93d9086a513c4114f7b9ef610cca2788229ef73dec41494890b364f642cf882327e236ec30285f5269e513a925d1d71ce54fc69f88826ab63509c3f58f189ef73354418828b105e0c4408982faa913208c66a883105165224a6b815306ea209478c842d0852455441782111ef552269ec948919aa20c4a3c971f0b364f642ca859f022656c466a88310516044c774924aab6320bc804924d2b62513aa44c8250862513aad8ccd510620a2c417835f29360c44b6c8dcb0226)) (q (ReplayFast.packedGroup 6 0x52b4aa1976314da29eabcdca351be640749648a231c7a5e0c6cb9399265226c471895392cd229e488e94af2aba267c8795789af124e64bcd923b1446510cb03579baf065e24bcd8ab100ee38f4511819902265aac79994ad2a8658acbb15399af362ac46cb8a7d295a550c5369664af135e249cc87cf0a4a202c9ba9789265226c47189111226a20a454294fd1eba044c08e97832b953d760d69789101614949cc87cf00ee3d740cc95ae9ebb064c0a99058ab9754e453e93132906572abc4d78914da3d729bed54329595e26a75869704aa4e6403b93692e62192cbc49160a6d34bcca46883126d25e8a9ccc82f273229b488a937d10162ac4bcd8a7b223652b4aa197632cca06b4aee8a23298e581a9bec07714da4df4972852521ce4844558979b144629eca7e8e3d271d4df688a882f26fa4ca44d88e31222244d453d911b2b5e409488897832aa6456cb8f882902a24064a775025acca572c0898199006e16d41878a6d00ee29dc9d5902502a220b412c81d519aa07bc8d68a85151a2a8c72686eb0c4e5084bc39728a6fb4454558979b14f6446ca5695432ec659940d695dd1446531cb03539984aa0c3c7ca94eb28421bec34b978925e652344188e7f23961f9c30693992cb95e2653691152f1209547ca937d061e508408e918325a23a7cbe38830a6fb28d46f98a7b22360c3c511937d1c7a581cbc18e31023a591cb7889b0a6fb531cb32953926fa4472be3c4e32cb93d7688a8ab12f3629ec88d94ad2a865d8cb3294371446531cb0355af94da445499489b11c62444489a8a7b2236407451196072cca4474a5795af2bd63d729c7d7832f035e04a56564d94fa4c4a9bed5af295d35ee7189110ae3f16d4b038a2309525c7cabe566994fa29e47fe576390522a0c8059762a50310343f99280a8b3145c68c84af08d6516299ec80b0b6a145c8d68f0f267a202c29887e927023a2c38d9054a9fb389488d8a6d14f5365e7128a7d2235493e53e8a91249d48b641289b1259237bab55ce25223658ae5368a7a9c032a0c4148e252232446c8058a6f14f54d16418827d2ef157963069126a1ef43dcaf250efa1f65912909cc0522564f5c90990eeaee720940dc9772acef3fb41938eaaac7320941339548a39709f48e58e9e9d173a2c41157cd8e8e1204b9e57a98c1a1a4c3128793216742cc6af51cb9aea39fabe7c48726a54d8e762883f0f121992745c7931d164d8c141860d2f9e1f9c9ec91cb2f525f3441296392bf25254b3b93450df61b44ac3882ca68b1a9c9a28d5eae7b1834312882d25c6357a9a2cd5325cd58e63f397cf0c1a4d8c1418e8b27b2472cbd497cd104a371ca3d93811fee1becb1c965caf9b10a437c944125ce1a9c6e395fb2f9959deb3b93450b6a209a9a2d659104d5ea6b3b84a92f5238342c49659104d5ea69ec860d1d16472c3f395d1104a5ea437d86d12b0e20b2bd4c6a7245e354c73992e72f5219928e5c68d2a5958e63538d311aa636eab3bd36305060c44b3b963923961bec9a282faa39718343f396770d4e354cb1c8e8b26c65f3c97391caa3db095412156779d161a5c34686931d9251044168d310f262094b2e94bea3970a0c8e59676a16742cc6ba8e16a3970a0c8e591ed2ddd59de30686a71aa61e4c188865b1a6259dc6dd5345a8723fdab3bcdc723360beab1cd3631d160a0cbe787e7101610c421984350dd64e04b1c9677104a39d46e393450a4a209a9a2d3450622466cb9e8eff0c1a3e6c3958e01215e58ac914c4811abd3a2e9ec8e8b289e20b2745ce8b26c60a0c3f3868d2d4e3e4436d86cd24525aac9164d5f9a7e357a914c71d0a6e0a0c23e92290242359c7a48e16a4531c74914522d9ce645c4951922d0ca6365ca7e4e8b8fce1c7429b8d1d1a324f6474587932cd2121c41292a71af620b4a27970325c65a9cbda5363a6c6202c9ec944f105947b6a1c91eca8df1e4ca378e0d1b7d4d8e41793d926c61a34a9653638e1a1f9c9b188269c0b381437d937cabcb5794b265369868a0902be7d7cf1059552641280492a915f3ebe786eb0c1a5f3c6e184351cea1a34218882521c620a49b48f9b0a62202c6568cb31c9e32d43f386a71d424e3c6f588272f8e370c9a88eff2d855f1e41484890b925f1c7e257cfa7b232b46599326af9b10fc21e865a9d1722a42149441233e3a2a857c82f2e7a42babe5d279060142be3ab90af05ba41fabe4c1a9037a49e2be3c4b320d614fc82957c5860e48aa6ffc7931bfd5f0e4128dbd1cba00ec7924f6d9d8a3db433250bd8b7242f2813c379204d5f0608e812728655efe19394b4ac0734747649602ae6f5cdc9ec8ed2af7b49cc25485b51c1636fc1dc8e95098251d4951909aaf770eec01b84beae975d2c41957b9881a1bbc35357b7a0a622ac8174d8b87721302ba0c311021a0c02916d2a3061e1962a8dd51b10654c86a6f9321245a5d02acccb85229656626a8cd511b154fb641787cf0e1a3e8c6df88c927d959be41191b72cdd40de41283c50b9e40da69fcd3f0cb55ed631395b6aecb5d9441451819052145c2e591809ec31bec795860d1d923d82968c32725a15ece34b8832af63209403b8e5d1e615ebe6598cad1ca2385287fcdbb08d643fa8a1c28b06a9544ea9f95132776450abd6c1251ea15eae41485d7090a3f7abd4d70310595e9ea288f0f105e) (ReplayFast.packedGroup 6 0x5f062059188a22f434441590f12356209ca81c4770b6a5e4a868c70d1066464439f90f123ba5584414840b2312434419297512e5a540c88b8824a1a31c348c895611052102c8c48dc1106643c48ee873f0792434409397c1024646844128e632876597411f50d1a1e21c3441982f90582558441491dd232243440ad8e63081650f49779188a1a31c3441991910e8a1c4439f870f21e2434486b840b294246246ff8f6f079237f476355618e1a20cc87891dd23223a843a2873f06ea054c868821b043a5b74163956123120f247638dfd0ac23f22a81d7ad0246540abc5d2752625375e6eb86bf0d7636fa8c8d191104a5e2c38690f11caa59ac4164e55905620b4baf88292f820be2b35d0f10e1a1d043a29191104a209c78d8833042259aca8385b508ee3954a6096a12f161d0c388873f2dde5cb418182f92bfe4fdc08f8e67289a3bfc94f86f9097e365470186a71a5e35428c8c70d1066464441682112a0a094c4115043876e4a928c8c70d232220ac3a187450e821c4439f90f126f23c649d294e3104e20b4baf882920864b946fd90c90aee0f243758e730ccd410e8c8882b0e1a43c43a09379105a5d7c4148745104e503c3888f1929c64e9434886eb0e86533c39f90431f360f249c986671a6a4f6495f90412422208c27a93df1aca49caa5bd1031e254a2e1db928aa9e353c48f351918e821c3c388938126f21a3c9d294e30792464278cc68f26f15e2e386978b21e20b0478c882caf170c9416087430e821c44bc586eb2ef64e94353578b8e1a20cc8ed88252f161bec43286a7043e20b48fe8822af171c3441990f12f160d047fb8822af17433c108882caf6b1bacbda56698df63fdc41155619d4210242058825105206b40a98fc8ab8f0c64ae351ef8f26183433353ab864e459a700ca8d2bdd5236a1383752d5d53e6412843129f138c671895412a1e514cacf57899af65e0abc0d1152f014df6721927522364c4c9be4def9af637baa88cb6f2a213f5e5b78fd6aa1b2dbca86512196da3f5aa14d429224159bea148b58a63f4c7c8904db7a63e2d62a57caa5295d54be552952e9be737cc53d4db19be629f2712cdf31c4944d689a8a7aa4eb44d453e4e43a26a389297ad2f51c8543f697a90fc9c7f4bd453c54c7a98e38fa888d4c7222138c67188e3eae874a8c7f68302a93701dca4d55738ba255caae5cd252b9538ae7159742a4d349a493a55d9824257626d9cdb31b6236dc76286272445472e87891ca996b32d4b374e679cce20cab9ad735106543fea9490fe999b333441954c9a9c6532296dc52125b53e5e7158f96af9f1c74be7514781da451ab75d6eb10655d9e3459766adfb10acb7e56d5adaa20cab63d6c710454e1e3ea9386aa5b1a34a965161a2c220ba85ad0b510614d4e9a98830ad373454b4d4d919b2220cab57d6af106556ee68f95baa117422c41156039a2e580ab3ccfed2cf1486e38b921aac171bbcb05579b811e3d7ab7acfed2de9461e3129186a623348498856f19efa34eab74d1c91ecd53e6a7c88249b2f193c32684bead3f2abca639111226a48b4b4f8d970a2e4d0a879c82513624b248795607895249ccba353658c561a2c9b252ed8c4e4bb2abbd0f12aee20baae5d27308e213226cbcd972b9552b608e90f122be4774418528b8b6a4a2ab47c70d2d1d493e536924f298e444489a8e25155e29ec88d94ad2a865994b4f96072f06288c4cf922d2dd25efcb78524fa49e5e6cbc489af1c62444489a948d1c024eac254808504aa209441485d70a3a53ac8f695a50fd6103434b86fb23ae4e9c7498dbf0b4649cc1dc91ef077e427c22d9560a7572ac4a5695432ec629b453d524faf12523441489af1c62444489a8e011506288cb03924f223a4eaca57579baf1226bc7189111226a52347008a83105220949948ab1295a550c92796072f06288c4129329266a04fca5a5781a2365e02a46d48d2f1226bc7188825010a4ca4bcd548da91a5e2412a80852cd247b4a96978b25e652dca1b83192eae34449b4955b1fd620babc5d6692f165e244d78e31222244d4b748d97010a54b48f686fb04aa0904a4688252c9e173c2da9659105a593441287eb081a4c0c2d1903aac9b2a14b26911d295e5ebca4195392aba0cbca4a8e7919d555761079314af170214ac0882cab9752b4b269542acd30214bc489af1c622094a7591ed0d2e1bec8ed88312cd25234bc489af1c62209499295cb095220942e783cb2f16557493755cba5e6572c13e882f22c2192cb985669a86e593aae5ca85222244d451196071b2e4774ae5555d8c0a5732a46d789135e38c48889135104a43c4042948d1446593c80e85b52c0e4ca4b2c8d9729d647b434b86fb2aba26bc7189111226a43c4a468a232c0e365c41285cf238a54e4b34911d295e520c542926f0fd61034bd38d89288240eaaaed1db1062477451a95392cd229e488e94af2aba520c542926f0bfe267cad190f2af37593cbc2c1992f09593e5589111226a288cb038d9714fa52b4aa18a6d2cc95e26bc490f1291a288c71e91352c9e5e6ca75812502463944416564fa2be20c48ee97831b2e29f4bbf911d298e54e4b27579baf125e6c878811d05f20c9c8af8830af375e6c51a8df32d564ca44d88e3122225e0c6cb8a7d2efe4474722964ead57044c0cc8a351be601dc5588f332d56))) (q (q (ReplayFast.packedGroup 6 0x49fc0ac96e4a17320b485c86fb0dd61be44129587104542e634986250c0a42e43d797c1245e39cc7735439842220b2be0d54710565ea4418828b1b8e5f044158831104e50e4b3857c1904e573cb3883112f820d7c41657c1a4fe45ac9a7c11525e150e6188943925e1340e2548d02aa8f5ea4418828b2a8e4d3c1af882ca69f20b434987eb0c0a208c12982111f125ea4418828b27c25b8c41280910c4a513c9a788270a3a5f0477395a50cda19ac2ec85c327e23f9c90f57c18d26181412986252f823fb479c554790520dd40a99165105959c62da9658adc71be49375647a546591a701ce0303aa20b2701ce032f5220c4411882d06be084412790bb0516371c02f96e3262a4ff2b71c8270a3a20b41af8211049e42ec74c8ce1061e0a2c41596e31c5212a4b3890071f5a430c74b87a90f4e15dc6e495471b7e3b7ca27534f86be0a2c6e39315024a57d49a78ddf284e3a84bb350d7a7b20902afac15d2629380e70197a910620a2c9fe95f51fda20a41878dc71046095431290d7069245ac0ab8cc32c3607bc37d86710c0a199286bd7a910620a2c414837522ca20b2701c1d510595cfe08e92aaaf535ea430386252e7e1e4c70150eb995e45ac875573fae7e20b410897a921ae20bc141943b1b8e19bc33488272b7619a4337882d06be0844312871b0c0e553cbb681530d261f9c37c9603245e18ec31e8dbf08e23d049b892fb0979553e336866b0cd219bc416835f0422345c68d8d1d10521fa428e8fbb2a9e176c2e28fe7218a3a644118253010a42ec77f90e9289d56ee41595bb250e32bc70b8d171a36347475290e90c723d6a70bd123104556ee29286690cde20b41af8355284e56ec416835f06aa509c334866f0c4a1c6c303927f0d261be4b01922f0c7618f46df84711e824dc2addc8290b96553a936c6f924d95cfe86b973f28754a1e6f5916b104e20ac8c08dbf25ca37ac8b5882b1052172c943573f905e0a0c1889170af5350ec86b97a92e7e20bc416835f0422371cadd95f92d86208aaddd43b1e9256ec70b97a90c0e1c6c3f487931e0a5cf2bd4cd171a3a3b2270bc693287656ec41687e70e36385c08f8f4925c65ea270bcdc721ae20bc141882d10521f9c1af82110c4a1c6c303916b24fe385c37d87932165385e6e3916b0f2620b410890d7105e0a0c1af927f0fce2094312871b0c0e39fc70b8d75213250f441157c1a1325f046af55bb904a01e441153dba03a55a286bcd1b1a3a4b9c8a84fd596823f52a1dd1db104a50ec41590d705161e4c38d86071b8e189441693db0f26189430395bb23b62094a1d882b09521fa438d87930c0e122c3ab882b0b9214c43128e8b1a2e347427b90291afe1ed440592cb1b7e3d84a1e8822a7b720a41ba882727b618948a853db905e0d7c8b2916b011e4f6c89892cb0fce4b8cbe6922f0eae5ef416e9554a7b7345c68e8ec8a87750ec41286f907961e4c3038eb0a877435c145943b27b620a41ba81530bea20b48b2882ea7b74f6ca1d848b0e361e4c30387e90eae36646c290d71b8e56ec2fa882d105e209c24587e9051614748f38fc506ea45927e2d4351f8a43246fe8ea1215e59f498a507b9bfa4102857d03f10454f6ea1d848b0e361e4c30387e90eae36646c28eff21ae0a2c6e392e502b605740a9834327b64c5441395bb0bea50d48f3882f215e4fc486482dd25460c44a12907b28ea3b04861863d1ab2198426c93c4a8771894b0150d79a2e347486b943b1046361c6c286070e361e4cadd92291d6e1beca1e50d79d92181c38d8625217148a63c987e726a61bac9144edd8fd23b72a1ed58710593ade3c991271dca4d4c73f84811d6d50ee41286f90f2620941e586071d6146864158525283541c64189077112641c29e4d0f10e1a4f2417c5247905601dc923579f9f365e7a8bbd177106537fe411932f00ee5982850cdb91ca242828a8c5f522a15bc641283cb2de24cc2b34c8331d925aca9ddd5e7277654327e4c07f264d467eacd951127774eec5a95503904a099c9b74f29904a019c0248e5d00e63ca2a29d32910493a8e0bc82ef1d45543ea1285b51e8538a6a3a8477105e0d7c714549189665262b8bc83104fa4d147c38dbd01ea5c5ca488525104d531ea6395412a1e514c88157c18df6090a67ac82b012206cc754552f94da54bc4135269904a173c1e59268aa5f48cca97900b150a3c4a67eccfd19ea41da868c517268542663758d5e9f9f3a2c7e7547fa9be40747895189aa824b84718504d9d9241329bdc6e70dc21b7aab0cf1325c243f296bc28d03ba4b5a88bc831064a41d2945c77f251546463868833232208444165191a322445c6a68d550e1a20cc878840b10520dd4ab0937b1055445e88b87430e7e43c48c4947f064a55aaa3fd6ef231251fc412870d222e1d0c39f956b105a20ccb818822a8ff462488b87430e7e51fc8c490f12e5a4264415882708ee46242da9792a8ff0c94379947ea1331cfc87891dd2ac2426288bd1172312434441597c12a06209abe0d1172312370438688332f8220a41ba90d11056464475087450e7e1c3c87894792dde46ac16383c9233e13bc6fe8fc902ae398cb3492eea22f46446a68d550e1a20ccbe0882906ea434441590f126f61c34419821110594dee86788271f3611dc9bd57c1a3225f04868882b0e221c3c68991171bfd) (ReplayFast.packedGroup 6 0x32dcacb4dd7aa7e3f5a9b1c60d26c61f2c2bc8dd71ec636b4b5f8dbea0bf417c7cd96d6a0a746dcac05753a7b25d4c852555f86ca41fa9afce9920f9494e9298ce4a95f563471f8a8ca8c32a145469461295d34e669c90229fe320b412c805f1fe14baeadf92ea9c772eb411b8baeab1b4074a974fb99f7233ccac6519f967e467a664d535199155b6a9a956ca82b1ad4a6754039dc6427269cc50d2d2934f669e8d390979467eb37919ea847521c1439170af8711c4a3b4cdf950a2a34a57901d28c329b47894e1da1e25a82947c283251d5b56419870d2da9404e8098c351c39387e41996d520961a6c8aa4ff1905a07541af90baa7db34846928d2927d943e64d88e3114da29dc5468827104a43e4abc9557aaae4002661c82500ca03247934cc78c4a45429cbc319049e4e5aa22c3c928893c26141828b1e1220ba801c4ff20055b467fd952aa05f049481796d12ee220bc415882d104e16d48dc88292a4e3f3e7e7882aa05f20b4bb8882f024a20ac40588ab050612b48175511a62659948dc8a6ea5d7566c9759510a05f20aca9394ed10524b942e492dd205d5b4641781252da220b4a9388292372209a664ca8d2a5d5b4609296d1024a20ac6648525104d332641181251056202c6648cc7198612b47f888251c3e03240328f251e4e08ec6fe946119bd387e092882b101612b47f8882510625dc41ba868d104620bc14181151b82387caa386eb2f8608ec13088272c125f042da938108d6508c413846b1b9e51dc265906b24e5508ea118e9928061ea4a0a84cb28ed508e41797710506208c4188375024a20ac40584ad1fe2387c4128cc9198632c4657942321063e1c6de80cd1c755f0e4179771050620c41ba81251056202c08f84ad1fe2387c37588252a8e4c6c3468cc9198e370479280cb019e03347c38e3b2f86373c9af81251056202c2568ff1104a5dc4418882f05ea0c74aaf81d310594d7e83a90730c1e37949af87af20a637f4822816122ca20b29afc6a7245e590499b56d1905246e4413507986e20dac41e506b9d1e1ea46b150539056202c829939b1c2612e48354e3b824a20ac40584ad1fe2209441797712a8e20c498d8375050637046e680f52f2a41cc3078fed05ea0c7471d9079104e51d4b0497c108661b6c6af865b0f5e5b4270fc825275e4d1413397c2aee3049441584ad2ee220cc4058e1f214a4d7c9c08aaf022a047c5118e3d2f0649d49dc93132a864df451a8ea7136240744cf882510464b24b449429105242e45a0966f2776414c5428cc9198e330c6e0929d1e7a301480e8823133e37f47fd882f222620c47768c35182e2e6436886db0dae209496489b118be20b45c282532b362e948978b8d2e2e566418781d503de19c4b698dc904062d2c77385ff104e29b49c88ffeae2f305c4188dfd104a3bb413e95992c8a518c9a2832504ce540cb8b8dbd2c8207fc9d7860f2ea93cf63bf8f3cada7208c129883104fa209418781d503de5b4c84180c92e2e590c0ea830f106209f44118f871d2e5b4c83a836706ca4d6c84156438c1e3b9ab8bc83104fa540c0f88f87222d444e4d8882525925a245a0953f16a62d2ca31934504ce5f0ca6c8a6d22254d7e0928aaf022a047c5118e3d2f0649d4419882b10165dc49dc93132a864df451a84ad1d4e26c480e8e1f133e209441192c92d1250a441490b9168259bc9dd90531992331c661935f21e21c6c38a8d89105e301461a862f104a5c5c9a282671bfa518c41296412f86590cbb357179ff620c47768c1718be2d2c5a9953f1fae1bac7738671105a2e141298b8d174e44bcacc97172c894d7e3178d1d024a2abc08a811f144638f4bc19275106620ac405977127724c4caa1937d146a12b475389b1203a387c4cf882510464b24b44942921722d04b3793bb214a10cc62f8cc91b824d7c5a58b531ff630d4a9f9121253a53248a8882f10623bb46028c171b062e145c68ba7225e566436896450c7e3b9ab21d427275d5c5e18781d503dd4d7e419882b10163a9c41190531bfa4ee44149463253a1814418832510164d7c41795032e2d387e4198125105614944135599a29656645de8e1f2266590a9a2c831064a4d12bb8c125105616d44135341a1e209f49a0529d905620cc4058ccd08664292aaac6071a7d5e5e6598caf021e5e5abe1c82500ea5f0aa02d4051065445619796ee9b6f2cfc6db4e0386be541a85cc823104a4b244cf89b1155e407451188272ad246e45425371a4e636fc1dc9370a09f413c41754398b6a4c94a018dbaaf8320ac405968aa69f0c449a755478c4a5ea441891512a8e20acbe0943921723bfc2f88e03105a0d7c413828b222a5bfcaaa929d24c2208a88ad7bd0d8649844114e039c0642e42f88eff105a0d7c5c2943914da44544139547155e20ac3129151180a18143498b991ff62cdcbd488311dda0a2c60b8b4b1b8e2ebcbb8828b2dca20a498097bd06225c1abb8ca351be6446c71c91251e3e44a4bb896e32d0e3d1441286fb2b0e208abb8c829150a49fc8b5977106220454978577194465ef4b138d1f2cca4e44aa1977129862cfcacd8b53174a54fc5dd8b8d22662e8489b8bb71c3e4e2460e8c2d24ce20ac80e84a90a4a2abc9e69109178645244058ff1104659144cf89b12df255a2933cc0924ce3f6479a8e41202630d470e56e58516)) (q (ReplayFast.packedGroup 6 0xa2cb8d85170b6a11dc7da916d1f7639ec6748662a6034c04414882d1dbe4c7441285cb2daa20a44168edf263a20948c296b52c2e3d42b6ac83122da5b5465e8df8a63b094ca6897032d693b7e4148edf26025b54890882d0422094c7c48f4aad67189ca824edfa60220a476f88252d663b7c418931d10595acebd283c7085a492298ec28b104a20a419393010b6a145cafe957b263a513a76fc829260220b412980791dbe5414a2782152d653b7e41888292d6a145c2da8edf0b9220a276fd5d91e914c0641688292602145c76f88252b065b948b69249085a3f648894df984a60844a27824727b237e28d8c8290fe646c49254edfadca20b403c93011dbe20ccbd1869723f93b7eb72882d00f2513a980d6e5105220c49808edf104a20b48c2c5cb064e145c8c285cb0a2e0a2cacc9750a30b20cc3f587cf2e0e461417c965b21e24ce482d570790664f64214842d26725c1a76fc07904ce3c844165301905a20a498088252dca3b7c31490c104a64f64214944f2df250fa860d16d24913b7e4189301105220942e5840d0df2145c8b6924920661674214858d085a3b7c3f587cf100e2004913915122aa47647ac90c12b9a3a6c91f857908de4acc70494770eea36a4ba090609dbf4c04414916d24924f64b72944f10653f66414924927b2513ab7cc21510661facb83d1552d5d4c069808833105a094c418832700f220a43f587cf279a5c1c08693d52df2084ca0383011feb4cfc09d81391fe95be641682531f1220c41939301106601e441487eb0f9e4f343bf916d0f9e145c2da96a925523a6c69183b92c0d4f36419943f0d2e084c1078f232bf2499e87882f8ab0f347c6938f4587e638bab83d16d0b6a11dcbc9877f105a4c044198801100e1f3c41487eb0a2e334cb5492a91f7648fcb0286971e46455420593710dd21e3490b53719d264dc2b02c7cf0b6a145c95496a90efe11dc1298f891d36348c9b85301adca01e4a27882cadcb20a436796b52dca448498096052e0620b2980c8292d6a44849b0530b9d424c2ab72c831105246e441497452d6958269c09608adef1bac31396f69d4f012408f962eaa9b20cc29293769a7b19bc69e8662997b1bbcb0254b58aa6155435353ab88161a9a82fd05f20c1581641284312c0933de72796a09a97352c25e4e0190522a0c8058e009c0720cc1088e0299f733ec67b539f9a864e7aa64c30706420c02855c30d06ce096c8554cdfabde402c66f561f861e587ab4ccc2725f21c847354cb99c4a446c5368df2ac77479cb1d52d1a9f64b42acecb3716963fecace4cbf9ce6406a7f8cff12bf1552e6128c2724b20bb4aa5538790064e1aadcc3172b71578e4cf95e29983330465f8cb9104601e4b4c550b95322a6c98885872a15360e5a595bf1b0558e6546901d2a694cee5a08b5326753ffe7fd8ffeac2716ccb09552bac2a54aaaf0cdfd03665782988ca9b26222a62b0acd1f1a4252129a5cd271a525212b5dc82d04a64cfc97f96baa2db45b408685b508ee1dfc9a5575590661f3c292880b1fde412486d8717270145b6890883322da1a4c34a9754a2db45b42da84771d2312a426a9476a2db0f2c1e68823224245b4bd188311d222094b0a8079222a58e4a0356159046209403c83cd1d2206e4661899f222248b4b0a8b4b224245b4a648bc3186a2e6462f88331062305c07c83272e824eac69894b518060f0c65e8147166e4e0cb6f8ffb2a9a43c414696af22fa1fac5c28ea6aa9b208c418931b00f24334180836f062e04d4099954caf4720cc38697a2a99320cc405868d29913c964128f2526364042b5dd33f2d7645826c1cffb2b355cae1dd972aa99320cc3e785251e8d5d5627183c92cd93a468908e9110655e9641985252f4a4dda748c8290fd6149427484e307920f0cad294911d225d3476492e722aa4664b365741864e09f4ba056d590661fa4b6a512187964482accd1852b3220b2b0ad615298d401617c94cd1e7243c48025121904620948908079289e20b2890c5b522425d540a992e5095213a4bdb5121a242563c4145121a2420a2c8d551218b6a11dc3bf934aaeb70574bad5745823a3d228c3d1b12c8237ea9c3c6e3270d595e1ff83f32cad4c864cf910310463c4c9905015901657c2698c327021a0502695c6fb048d5c5e1b68354aeab5d542da877f08ee4d2abaac3cd104645b4baa882d04225c5c418860d07962094a5f8d2b0f265e3c271947c9a57208c03c8253052e3e0c65a80ad1bbd34ce9978e049e331fcc2058f18aeab5d546998d2b1a624052baac3cb104a5d54416882321c65c5c4189187297a5d142da877f08ee4d2aba2c8310c1a208c1e6916d2e8a5e3c3c984e328f95d56b8b958f10515b4e3078eb8ae2f5c5c2da84770efe4d2aaccd3d92b015c5e193828b2ddd462e85b918b2ccd44be193830f0609565e13f9596a22720cc3868ec92f453cf6a898b8ca31328f48c451b190521fcc8d854eda5ca1494a76529da42e56caab7c779098135c66b8956ea7773fb41978664a30f1a2c8c34ea7955e4e32822c525106533265428cc8a71b5e2c9be9543271935be6b78d631b7d5b5e292880b268d5486a30900b2bdd4d2e26a934aa8c354d4a30559590660a2caca4daf9b5e5482b5fc82500f2330a826c8331cea516482655978422565a7b1cb852b35565e1af93e0996f) (q (ReplayFast.packedGroup 6 0x482e417827d2e5a482a7fcc83104fa4c9412983272a8e1eb43da821106be3fe47088f8706060a6c6704ff9906220a47fc840d1bca35f47c396e30c1e41c2909d2d1105e20c49098f69155d484e968882f10625d044d8882500f22e6496490d71002201c13e91830b6a30d45e1944f18be267c5c28b4b1ff6288c71e8e431c6249d488d8b371c72449478f88311c7e3ff4aa1959d24265b7c1dc84a923e9482eb6f83b923e93da613e91dca3eb20bc13e8bad175e4f0cb6f91f50d723e1c6908f690982451ca11d2a31d75435e4169053906620c4968882f04a60844a938f1b20a604747a450539052414c2e590d72835414ea828824ac03580483951218332526a93ec21324f952be4d88a231c62267caf594aea60309f4193961e99bb2094065803f1c09494e418833524a5461e41487f3230d3d564128079105a03240308f5519ba4bfa6bec82d00c2574c11c92fea55f441c7b95541839a45aa7b4cbad175e408c3608f689bdf37bcaa057079e3e44aa70dc3bb1c3534e6811850b1a71596e91e9200a5a34b44412882d2cb65c1c957882d04a635f496888252602448414a82970422414c8db965f2846482c7c1916b1bbe3a847cf5423a5a22094416825328464abc10890d71afa0a5414b91b72cbe414cb2d912121e24c042da8477270e4d943bf969b1c0e52f482f811f008e42041dd92a4a0bf20947c1905f1b86175440491b4a0bf11dc2da8295105a43c44128f8322d6370c02f8ddf232a417c75093c50eb21d6c819570790665e8c3f396d70d2e5c1c96985250b6a3d4a819d2952065508eb2d882d04a635f4980828305320a14a9397a32dae1a5ca1152afa5a2596c8ed8824acb720b41298d7d21e24b444128831064e0a2c147827d2cb63c6c4198e610f9e416495793270486047c90586fb27ea53341dd85b508ee458425f916d0bea41dc8ca52af9afa20c41458833105a3c6c730965b051e4abc086932725e200bc4168253267e04e484352afa5a2209437c8d7d10620a2c41990f1105a3c6c3e790591002201c730965b04fa0a3c146930101f20c9c2da847722c21dfc85b85f522464c9c10a811f255e523479187db22da36a431984bf20ee5c226d4cda90bea1dfc23b85b50cde18fc7d4863d0aa25c2477c83f323f541de2ce859328d136a641286f91cf648fc30786a51b5241dc8198e092a0135f696888251afa46ac88a9508a35735f48d58830aa1318343c9916d2f25435e21890d6a4631a344059230af271be47584d7da60220b41298d7d2f26380c99f9509105a4c04bc98e03267e35f4b6b870d0f9e094c23b821106be42ec7bc82a721d6521aa84d7a30d2e53ec8b857939afa20b412985b508ee5e4c3bf92d1104a54246be882d0b6a11dcbc9877f25a22094980971b224251342fa85f7297a3ed46b195b51ace5cb4197963caa1320cc88997a30f9e1c34b6b9509095e3a3c34b96bb216e350c9cf873d1eca100c6958eb8ac7b58f437c860d11a21972adad4771a8656d26bec82d04a64c0441883271afa380c99f917105f253ec08f81191ca135f641688311e360c9c2da92d1104a4c046be88332bfa477417c9015023e046499393d91ea535f64188f1b064e1dfc23b85b52e363ed46b195fd28ee350c6be906310620c9c23b971b1c224d648274e7b8df2198a968c079105a4b44418916d1cf620ccbd196d7267139ee12982112b823e247a552d1905a3c6c96893d51cf63fd41478e611ca247dca5f97bf0df645b47a557bfa5a25efc9ea882d1fea0a3c7288e7b1e3639848fb8ffb16964c04146917d155e501ca5f8bc32e82300c61a8c5f166e335c08680f9064e33a45cc8b850372305c92b8253133e330465a9111270602bc05b8141245a050caa091f527193fd69688e7b1066043441683270602094c7fa4e7ba5a204347a452d1905a16d49688213041e39ec14794012c9539ee73d882d2eaa0c9c17c5601a84e580483a52d1905a3c6c73d825325a20a341478e61290d4b4641695c104a60c9c78d8e7b2eaa5acc2da84772f261dfc7c48833267e4b449808e9101f2454441987cf270e202c70f954d0fb610ccab991aea2a352fc8a896c52322597439d96a4a2a3094c7c4933f1e360c9c8a85051a4be4a928a8d1510efe1f3c23b85b500f2358c8288cd3292e1a546a693711b9a5a046bc53719ce64dc486f8662a92f5e4c3bf970922aa0ee4a4b575584a601e408f81191ca20904419868d2ea939ee7a4882d1e3616d403c8121289e1dfcaec84d32c5133a6ac78ce9105a39ec19393d5021a20cc129931d0426501c7fa8300a63b4c0407c832719d24f544168e7b2d6a4c7412981b900f23e24a5f8d31051e501c033805f211a05948b68cc1196a02bc8b38f4b19f934c64168e7b2d6a52fc6748833064e04343e785171a620c0266bc10d0372335a698d30101f2094c0dc807908ee59fc09d81370272029c0578d3099d320b473d88330b6a11dcbc98ce9105a39ec41987eb00f211dc2da97932f4a1f3c1298327279a20044038517263a3a44b0282152d5e455420595d31e8a3684ac385b52cb1561eac384771ce648fc7da878d242d3d16205877f08ee16d47498f450b6a59627a2d3711a3e3d12b02c8330fd601e423b85b52f265e943e7882d04a60c9c9e6960499d320c4a2c91129cf7563c98e825304225acc7c49301064e) (ReplayFast.packedGroup 6 0x183c74c94b4ac2711ac41497c32e8a14942da95d90b9a047c41681191c9e202c256811d2c261a34968882f2e4a189c7f895f92d863bfc9118db50cd63eec7f38cd2a96b52d48615171ae8a5f0c40585b50a4a46b2955d2ab0492098493c526d8c1a49b2970d2e12edd3a169b084e91d0937be71892e11bdd5d16968882f105a20ccbe1974522e2549c1418829230253b43f99617248a5254ae284ed2ded45c6ba2882d1066084412992d1105e0d7c2da97c32a4e0a0c41494ed0fe618347c491712d961a3c345919510664b44412882d042257041298f892e8a183441797c30b6a0d7ca65952710520a0ca7687f322e201e412495e12546189c41682530d961b547c8922f2f9208dc77992611d323bfc80391ceabc35b2c36b8fef1e7259e4345868f0d8a09ac9518311061a0c1c31390cf2bc242948e992b12e4e073493094cf1a1a4cbab65c82500f220b412982492b82189c7c897c9046e3bcc74c90070f264262be4c82504c20c341838079105a094c7d397c91efd5d1641992d1105e20c441697c32a4e20a4ba291b89eff20b4358922f1c0a33747bf96caa99f498485d8e99200e3d94a678ea1080a3c9c1e68e9a9fe309fc41682111fe244ba9c6cc0927193dfe416806104723bcab65c3cd0cc639cc6e68dbd046a4dfa8dbc3bb09795f0e968882f2f8620b48db820f042657e4a4a51b7af8620b4968882f04a652541208247023e046403f91b703ea5b2abe1d7c323b63dfa92ac6f924aa3caa7bfcf7f104a099c41680791e4150e689d94389eff20b441292d1105e3dfc18893d529a2084c80c9170a9a3209403c91fd10593dfe412882d04a601e41218f7f166e3fec4d88d7b144638c493a8e43104a20b45cc8b852f86534441987e70c1a2d2c91381b9259201e461a8bc325a220bc37d8f35042a083c1098cdd2bf23ce419396f52cf23054661899f2bd638fc7fe911f224a3c7c5368d7b144638c493a8e3f1ffa20bca9b8c0525ea337cace912d27ae44dc89e8e41221a3f4c61694e527f248541e196de9e6b2094416807923f93dfe412915b25a220bc4168f7f042640648c154d1904a01e4a27882ca09b20cca2c904ca44f5f0cab29227104a01e4be188290fe6145c416825329a23cd4306944f23fa4b8c109820f1cde515cafc840b21e21c7472c8e7525ce5a8c98783b709623bf430688290a2e199469f866b236239cc2df85cd23ae16dc9b1504da09a102c79551d78c1a20a43f985171a3e10148eb86a90b7e173435b8d6526c61f348075227af864b444179227292a18344128079105220b479a8f3923fa4b8c10a8e6f08160c9c7f6860d10521fcc28b85b528b24b9c9dd8d5f236211c47828d710b263964a3b4f35904a20b403c944f106549ae8868e40a71b3014417938d24d63f4c9458e411e6a44ec9c48eed1829489e08c811f104a01e4993882cabf730249c657c3af8620b2983cb4b1ff64492be1c8312f864b44417827d25424c1c65995faa3b33a4c6df57c3a5a220bc418827d23ba4b4441797c323b2489ca9384a92be149be302926ea3b320945cc97c3106201e44d892d1105e2e1491397411dda09f460b8c35178630148c1944f14da4764968882f106209f49138f1b23ba4d0a8ecd1dd144638c453b8a85151a2d2c7fd8b371c7a49d47219665223e449478f8aaf2a8656748ec8b8d27822cfc919967129b234dca7a57c3a5a220bc418827d244e3c6c8ee97c2a3b344b45d093d7223244dc9fc913d29ca3b8461691d8af874d0c414522794da4b44417922710625f0c86b90532e823014b388b99170a3724418827d23065d045118eed182e30d45e190232272094c418832704fa0d7ca278e8d04221eb43da927f0106183c7ab916b1eca07348495139a3ba53d671e91351c863fec59b8b4b155e589c71c9665224a550c78f959d225248549eb93f9226e5394a1cd13d185a39048eccfd32219489ebe190d71b924b44417883120a63c6c41492270b961fac8ec8dbf105210343f582530bfe1be43548e930d7a1a5410a86930f4a3bcc74c9438af872e1486b8dc925a220bc418827d23063fec59b90531002201c5a59741144638f42da8eed182e30d45e18c05104a26c403c8e31173249d4721944f095229b4b32911f224a3c7c69c912927ae44dc89e8e41221a3f4c61694e527f24854ace954323ba2aba69cd0231a725f0a882d105177253d2884cbb7221145368a68c2a9c5b38b489c54f79c5a307a9c4d38922714e369c48c1ea2372e9c5de512d974a44b288ccba51779389671291189c87390c88d4ff99c4a446a89ecc5f2279443e62f910ea21b317c886521398c244f26d9cc61221d4a2e630910ca0733a6481c4fc9901620ca9b1c7e926c550e6a1c88269e1343c478456078b6a581a659ccb31f91572e69495caac27145cb09506d821a41b29a0c2832681344e689928aaa47548c4154edd9dba20c2b4fd69f105536d66da8db2996b32cc65a520b841e45babdbd7b710554b5e96b8830a1a3434441552f59c7e4bd2be7d7cf10615bf629596fca63332b498c52eba5d6360a71fd4c71c7d435e968882f106209f48ee90d71002201c968882f10625d042da832724164b444178b99155e435c9098ff918be2e147fd8b4b105e20c413e9183166e5d045118e3d1c863bb460b8c3517863014a639275271a402ca7b8a6d14ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e561308f94a7a73bb49e9552baa565b7a9e1c48b0f260f2c2eb8ec6a71b1fac3c9860d091639d43ab54c9906218343f390f1239639fc9718f76a7830f0c9718f4aabbf4444bc150db90661a6486d52d18aee3594862501f9b624c4ab2dc6f92cb5594615d9650a04f09948134d579d324b52753d10d1c81598601a96609b174fe490a9141975a2ebc11a86bd203a450269cd01d22095296415814f29494eae3f593aaad2b5a5cb4a8d390a22362abadd57110594506a799140a88f1bbca23503d87e64312b79c5b91cfa3b14b7954c79c1236fa970d2e1298d481e6e98e7c9d6b5dbc75a4f49a8ba4d1ab3dc68b2cf54826904960aa423485c9d84cf984be33e28ffd7c323fe4844ab28f48a3ff20ac0a9948a9e935f0c415811d1e9220c27e6c42f1f9953c6a7891fea5674acc90384bc9ee318149604d3d86be393cad05211af8620944158077242234f41a391c51a7a3dc4bd497c31056047441281b300ee3b2c4149211068e20b4a278f192e1a36ec2449677238d3dc6be1882b023a3d244184d3daf8620ac08e8d3d065e3dc479c882e9ee35f0c415811d1a7a20947b88077242206cc81e94252eb63a9c1dd92a49a7b5f0c415811d1a7a20bc14196a31a7a30144d897c3104a3dc45118e31105601dc9088d57170a35ec93a811d2efe407c6c1939928523c7c5cc912d036620bc96895df166e2cfc9e08b8d1742446c8998283299230d4306882d289e189c1af8ecb1052402c54192e5207a29b49648ab1271a2eb45d793c328fe33743618235065a34846e48e6b2dee36f477f83cd19dd4e365c295c3271a44248a490fd2c89337641487f32f8620ac41281b300ee2ebc81196df19ba37ea6a2cd451a9534f6412882d25a25f0c7b8882b00ee047430681b3289e1bac76588290fe63c6423b903d284a189c9b2877f1a7a3a14be1882b023a3d22742ce851ada3fb4be1882b023a20940d980771d9620a4908815d207a39c49879005052a3e0c8f3964b1b82010c04c8dbb1e7e3a84aba4d6d8cb635b4a3e4e858efe507c7d783b71ecd4b46be1882b023a3d2441855d9a516390287ed4df133e43f266ec69d19b951fe5d68baf046608dc915552baa5645229c6cc0527195a0e5c29683229251fcb2257458ac2158c3535503904a01e4a8157c3af865d1499497452bb24b4474285252f86202c2da9349104a012434682672d0a411a742d7c32e8a4b4499e8828a5a32094aec832f2f864b4441797450a4a4d04346880b0b6a20b44188e85269203e42549753292a04748558eb32e02494c9b7814d199e1bec1318ea123e25802a4ad7452bb23a14a4a92d1105e16d441297c30a4a4d041978049106212a440593492ea6518cbbc80f922ce4dacbdb902108663ca4aa495f8a92b4b44a4a882ea4a7518cbbc8831104a01249298f871b7a509c1b790750296183c6994f299b8e36ec23584d328ed5526be1880b0a4a16d44128831065e12a4ba992d1105e4d04bbc93492a923ca4033826f04c64ebc9e8836f019a52ca742d2d1105e5764ab197c3237220a2aecd7c325a220bcba2852526822094346880b0b6a20b4375862704a601e4aec93491d0a04748bf860d0fce45ccb429127047a5dca893c82d2156189c41291271efe033c06691c71fda5c8c84c82371b9a5c728bfd7450a4a5f0c40585b52bb24d24412807922fe5cfc11e9016ae7f45fcaec92d1105e20b474290ab2e8a1494be1880b0b6a4d2437588250d1a01e49a08831104a08f4b9f830726163c947c3530b904a20c498d80f9064e4e14b00836f261545feaec92d1105e20b474297450a4a5f0c40585b526921bac412868d00f2094c9a0883101f220b4855811d104a4c6c8bf82db05aa0b6416b90111eaa0c9c08e8825007e05040a692aa9eab36f47aa9277229d45fe412883126360c9c313882d20ea4e14307942706de45fc7bf94c9265d3a16aec97c30c4e1bac968882f2e8a14949a0868d101620b49b58e851d1a1834b4282112e6a10cc7f7823d2ee53a367428e8d10595dce9879772a1cb0c3c8724e8d90620c9c968882f041e084cafc8f389d0b5f0cba2852510163a14968882f2f865d14292934110622e647768c171d1a2e145a58ffb133e202cb4f91251e3e2abc41292c9136237bc31386eb1bb235ec60294af23725f0aa57ca852f16550c61a91832e822cdcace94af167e44b49e08b8d1742446c899943929ca570c5d68baf0d8255ca792c03f1e4955ceab997c09d1b5d14be1880b0a4a3a1441695d9104a5d14968882f2a8e0d7c29297c3101616d49a486eb0d1a189c03c8253268220c419380f906ea49fc2548e8d1c224b1cb0c90cd2a3a183c16d8433270239742358f7f2e121e8c1dd967f21055766be1974510525764375880b22e25c348265171a5a220bc8b8811d1062591c1938eed182e209441497c32e8a202caec8525201626c46bd92c9133e37bc93a97631506390c3138ffb16964d042da8b85180a587c59b911f224a3c7c61a906d144638cc71f8a6d1c022a34ab0959d2af22cfc9e08b8d173244b45d0911b226650e4a7295c30952573cabe90230d9a474a8b8d7c3237220a2aecd5d92e8a20a48b88e8b1e9220c2aecc82922e2047c41681191c9e5f0cba285250b6a576474588310d1a4b44417880b10525c9437582532682551c366938108d6584c0e691692176) (ReplayFast.packedGroup 6 0x20c403b97c3279243c413e9161105e17d43e790c31052483c6e092bb28ba40fc82d53c9a38a46da861c8330fd64aaabbbc11d2eed4baea6192eb24ba3fec86151b790620c9c03b811d2f8646dc8ad93c905f2483e146920e9c034f5c90a8e00a79346dc8ff8831023a20a49e4882f04fa460a9e4c8330fd61a349e492aaa36f0474be19247236e1bac8ff88330d1a20c403b9425033206749c28831064e047479c5385905e11dc3e78cc70efe4a941dd83b9076e517496a918b1d3243c49c2825321064c6c8085385906203e419393852c02509c6a68f7eac631fac2ae9630a5af0b6c16e945b1a6d46de5c2811d2f862e6492391ff106620a43f5851d236e26c48058a831ff62cdc5a58c1710625f0c55894250332288c53692d71c7a5d4c89a882f180a38e4bb18eed224a550cace8f1f1c624784919925d23e6344c5d091332712570cb7695db2bd645028dbc8290c4e5d942eb84e508fe3d649db52d790521fac28e95f90c4e1bac3e792a9254a5ed41dc9238ae0320bc23b92a50efe0ee48c5539581324e5281fc0492f8604749239425036640fc418832723fe20cca1387eb1052053c0a880f91d665c0496b882f299a4e542818477236d3a9eae18ea6a1874c8c9eb91f3199e4e22b92cb4b267654cc72393232e4936d6419852b0d2a416a7f8c75f28b552d697295f8aef32d2cac6925d2ef14b865d08e412b864b82b09d20b26295c969eb8e00a3a70b0460a4db385064ff2716ce2d1b6539a61458e69064a5b727ebd2131fae3902ab9d4df2ae53a9e8999389a9ca4e24753526b969656fc866557da7f247ccabe4e01a26e3802afdd5fb24d5380689e93f91c023902bbccffb23e53a9e7fe910f1d4d49aeab0926b182a3bb4bbc4ee19c023b82741c5d91d0555f65d093cf1bce5582935ce2d24d5558678e913b227a390488692519ffa58449e992509c0338cc886526ba27a3ff4935514d98524f4c8a65647ac8e47ca719d4e51ff94f4e9e98c049ff337cc7fc506d9b623fe2888d1111b61587e8c48db0ac8f4974826d56d2a5d45c65cc96ec9a27344c72356edaa7e391c5d096eca0af1bb482b570994da5d4aa8ec8250df25bc2b70d22f2dc15dee375977aa19b3fec8945439969654cca1c53eba7424faa6fbcdf710493d269b28f489b2750acb338d451b254b1e78f919f203a3322929c7e72f9e494a708ce3f17413cf67ea8f3c9d133a84744533b96964ceabe0c5810ed2423a7dfcfbf113e3832ab9cfd51e7a2e82a1ccffb1bad52be7fd953e9a272e148f955d9a3ce36fc23f85709b673ff46d995d89faf4a2c9289610a6472e64a8653c7a78e4c8a970d4e519673ff4945563b9a3e58ea76cc8331a2a3b62813c333035e409a656ccad1965444688892e12bbd4626bc48d7b231158466179610a21f30b48874db3985a36ca7fecc2d2c2144b66058c1aacdf2d04b375213986a484a89ecc352279442e61a910aabcf579c896550daa1a44b278fcf1f225944a6af39128a257579c8955535aa6a3ff2a89d5131fad38fea898b8eaa7f54fc5c74fffa1e20bea8a2d1451ffd4a6694c8826a693136c9a45167a2ce20c2794c5171e513b7676e8830a143073c8504eab9d5620c269ecd3d10654a0e3f99282aa0f541c41952d1a5a2209a7e6c62d1f99511ea238824a1e743cc41289b1259238fa65bccb1196d345e68b8d129bdf4474983569faf024c1a7f7c7c90fb61f1a7d6d79f1f594c8e9918dba9f733ee44174e8d8632466c978532f90661a4c38a8f22ada32d2cab496d0a4ef51749f252ab90661474b564df7878a37da7aad1e50cb53c969f4945b1b7d4c2e41987eb0a3a52cab9fc1c927f55c7634b868d1c2936b66d68ec4ae4720cc40590da9d575c3475551b19052170c8d84f7f90661f3c8aa8e76aeb31fac30687930e1a122c9e09758a7ff20cc38693fea647121479d54b3906652cc82a5557a03e5184af7955726454f9e6b4848527cd5dce192827d2ddd449e0488f20a2ff3bd488954b391b6412a9fdc20f27f54f46b9a88309dbb39d476e529988ea4a647da568f90661f3cb47570f970a5c3ab1dcd270a3a58ea941c5170aea120c9414ec3a74a3b0a932c25103364992b0ad615204534cea128e0aabf320a42028577276155261ac836b22853ca63f9848b0b925d328b3c7930c1a42b424090f12f1e5a32b1dc48b0bae58eabbccf75105d333e72393f8ab7b0c7c1838302a23720f47c0911a9f430d641b68fa0a23709440cd949cae2f0d64b8b53d3a7a6300ab87d14b2e1d391e723911aaa57570ca9595bca6df1bec1338d5ea3b339441278248a4df1be4349926e9d9f20a43f58ec91d9e4762af6d5ed1051494e76495d0aa0f0a0ca83530f84c24c3aaebc68d0fd6575abd5d7ab10513ace197811d1e71525640582671e41498e5cc9262aea744d47214ed99a3214cc76c5047a62a3ce276ecedd1b754d26ba184d109813cfe6d2883eac9702441338f20a61f092c1244d6d88063c1ab6ec21d04365b72742d7cf24a93b763048edcae2b5a14b8a556f9dde55bc41f57ab8a665eaaa5bca3514464074a5b533ba6762e326a5c79309163b1a87ecf932efa0c0ab82c1232e0933be0d39040a9ef302ca7b56f79f025df41804cdd975a2ebc11982372ef93ffe5a58ffe9f633ec44124ecf9a4e347c41487eb1d9210146b588cb1d9d)) (q (ReplayFast.packedGroup 6 0x175caec4ccf9faa3cf49918ccea01b1dfc93b91e3076e403293bd2771b75423e3e788d709f63494690877f08ee1c3424087e726ca45ec8478db509f611dc6928d2122f61204847857d0f9e1dfc38687392f824d9478788050ffe235c40587b72362209437796932582473420491c92ace3a1c2a08da7254a375441f4db5a0b636d4a2e853b23c60edcae54dd58c7a37528dec4fb08ee3494690917b0902423c96c877f237a14f42a193e52dd146c6a6b91b0a383066408990e727e247a2bb2c82908fe5d942eb840d238256c299ac7eb2e9d595e9d296571ecd588e1dc9622a0875e4482157418bae4a328d8d67100ee4e360d6815324065e442568e0a999f333c92d547b90620c9413e815306be0dd41aa947b0432411a81dce5f1b7d3bc62e18ef09fbb47a47a1560b8aea487c9a657cb84fa5d2471d8cdd2f95482698a8dc7039a4824b49525390621f9c3c9860d24a6582c2408eaa9f0b3fec8f957978f263efcae851cd8332044c8e697971e660a147c24f15891614742eb92810dde3b1c1df9630ae2714742eb92810dde397cb184dddaaca20944148577080a57e46ee9712a83b20cc09281231c9e507478a563590521474afc85d7081a1bbcaf6974f1da215cc2bc963524e60efc1dc909f08b23824ab788ad1fb95ee6414851d100a1ffc46b8825081a1bbcaf697b9207658d43648fbcaf3b1bac31388290fd61474afc977b1e321834bce938d1dce1da48d88ec4a00f122c78c900726a542f6bc48a3514464074acf8fd0a3ff47fc41651c78c1a5e4c1e39254a86f5de45d0568fa7f2496e9eb93889d4f2e8488cd1191d4d454e78c9007ae1a39d28ffc11d23fe20ccbe1900710620c9c042915324b61f3cb478829286e3ccca128f39238e43c4b80568fa4b65a3c042900710620c9c8ff91fd238e085485e525b905e401c418811d064e3ce2b47d00710625a3c412811d23fe20ccbe1808522a6496ca1b9741266a20a44178dfd0d1a1bbc3f5840d1af61b749d3525ba3fe20ccbe18085023a454c8038831064e5a3c412925b26020be47f494ad299a20bc14696a52d6e53543e7847727de401c418811d24b647fc4199301295a5f0c0429153105e1f3c3f58e76a7df20a479993ef284a4e7498c942b1b024f1466284df1b25496e8ff883324b61f3cbe18085023a454c3468f4724b61dfc23b91ff10661f3cbe18085023a454c8038831064e1b2c36c92ad0d961b748ff88330d1a5a3c41287eb2e9e5c3a956c8291e6650947db942b1e72471c87892ad1d5d5c3e313925b08ee47fc41987cf2f86021408e91532d1e20943f5840d2e1e37f4a18944723cd5c3e042811d22a63ab4a128fb7243e50ac757525b905e04748038831064e3ce2b75d3770a524b0ab1cc9af1446567cb1c9233104a29b496896eb24b6537c79e8ba11c8e4fe46f39561279e5c3c5d68fcb1c4e54f2b1cca232c7135ee419868d26155bae4d78a232b3e5baa803d68f104a04748ff88332f86401c6bd8085294a454c8fe9449264e085437d8dc10fce3b9430684091cea416c3e7882f1e723fb419396771cfe35d47bb83c12de9535636986d922ed35ee80397c31af65354a45815104b204740ea830f1e725ddc7f68031273a189c0f78671294d5356a6a882ea64326bc412901d264135ee8038d7b29aa20ba6bdd68f135e35eca7097092f862ac459b8e39150a401c412811d2ac62d2c37986271ff65c848928085286e3ccc5118a6d1c6244d479c8b85262647847f6832d0642550ca85947f29865674919912b24ba047480397c31e720cb40428f33064251fc1938c151ff647fc41994d5180a2e148f98e4722662e64b538ba11e5a5d12a70d1ff10661fa4b4788250d1a10349bc5007ad1e559441250bda1e2430ab1cc9af1c6258e2b75d01d1e255a0e7fd8b852a625a0aa6ad1ff10661f3c34693ff29aa5baa700cb4b2b7e360cb928f1f22823802ba2d5c327114ffe9ff8832a4db3eec335866f1e325a9c93697451ce642f480394e122ea38842304eaf8efe3abc1dc9288ae6b20cc3468f192e1a5cd275aca231c7a344c92e901d1d6948ee7fd959aad1f01dc0d9811d23fe20ccbe1968f2476094c67a8f99248e5094ba9814f23fa4c9c10a804329460eec04c92a5105e3ce419388310c1a1f9c8ed8e04aea75f0cb47923b144638f408e8a6d2ea644d4923942504a62e647cc91ff106601dc8a98bc3156220a454197630fd6402caa18def2bf2456c9548a231c7a44d4bb19543169620a48058a832aca26c471891e1246656fc24587932ea637bc41993c11ff65d64796882f180a3a7c8c18b3724ba375c9918d1327ae4fe49c491dd18294aa64188c1725520c9c08e8f38a55320bc3e7945125524a941dc83b71b7e3b242ff96e3166e2d2c51189b11c624784919925d29863fec5c2959b1e3e344c8f993f91742379cab095eb2d05456e8ff88330fd601dc65b915b2e3a5ebc7a794ad255620bab47d68f236e47fc41996a700ee0474be1924724765094375879326c24f04313918f09ba382a9ffc7cf27fd5dde80c93fcad1f5a3c8ff88330d1a46dc3f397771b2243c48e25777a3fe20cca6a97771d6643c4b88568fa3fe20cc34691b70fce3c3c414848b2d1e1e4c375860d1e32538c6b98d3f240a13a4a1a568fa36e47fc414968f105e0cbc08e8f38a36f47fc419868d236e) (ReplayFast.packedGroup 6 0x20ba6d1cd67227e478aab9d561271244246128c2724b20bb469b562597323e2c307869f24162ebc98a8db922323cccbcd94252c4936560428b99105e4a8c37584771806094c7738d95284a5a5c65d957322313ab60d680851f1649f441790db25461bac129978525823ab441790db25824a8c375878d1dd2049498a91d9241602dc3078da329c6102481c97189d5b3ab4a71840920725c6405880b7273a4762756c3cb276a196c6ca860f284a482c98a8eac9b471b7c7738da31cfa36526cbc68d2e7220bc3e7941f20961f8c3ed91770e2e20c48bc90db10520214bc28477104a0f2c96086272f3248d4976937b1ace39f46cb5285a8564a12a0fcdd1254620a4b9c882f08ee1f3c97285290a56331c96191e3076e4b64a0f8ce6a88b55cca224d0f905a094c0428dc70c0a4c5402f8eeb2d8642447508d011a1e3b34bb586c32f224f126e8c6eb0d1a5ce441787cf18062ac441480852f0a288c71e91ff146a4074bb7937d203e550c9838b85105a305c4189467150a4bc42568b991ba2436c8bb904b22f21c5c3f183031fda37643bf8627133e440ca978d831e3e5e6441289b1259249f49ed93152676482c5d0860f05663b9c612866d2d2a4462bccc6eb07964b04bcc4dd190624bc42569739105e20b441485290a5655ac93e88250796331cb31556ba5e2049498a94071b8e482c181945d0c1e3fb4ab55739905a20c44148085061e0754855827d2b2e4bc41818125024639448ec86fb0d1a4b34b9c927d261e536c905860f0566439482587db0fc63744414882d10620c3c978868d2b2e0214bc292cd04fa0c0c092973924fa536c90582b321ca412c3f187db2092048c30791d90df65a7423b87271bb2189c77386470cd63bba6e8d55f1ba2189cbb48ee69ddf3bbc261573990520214bc28831105a4b3418792f1024a048c8ec86fb14da2e64728827d06060c8c18e91ff2842565c77681d51562288c71e8a35203a5dbc9be901f2a864c1c5c28c17150a20944d7958d1b063c7cb9c94dd061e508441283cb227e1a3438b92c12f3153766028627247a4c849da933b0ce22e84a6e9444ae731a3413e882d215607541878253010a4164b9c917721ca4dcc6768ce11c920b5c9d68d012cc15116b6f9118af335e6497652cd810a0c3c97881250246476437d827d2d3a5084294852b29c64b34412927d29b6371c905944528b94b36294852b079644fcb315069a0d2397283dd21527f241eaa63d295298d3cfe28e87eb2bf220942eb86ef2c1a3b42b47d4c324ba5a3a816d3652d254d56412851d0fd61bbc7bf842f1bed453e030914f210650949aa501ba0364582a4fcd1d25855b86b7e92cead1f375c68993232d1d55ce9c18d0900c213fc2618e23214d4bae5c292eaa9e74974adf932325d63094613925905d60bb43b88d3729e655caaaacf432a1e55249ef8ec126b651c674c83bb21153c96417827d23fe4fa48558f251b7e0b7490f907f06ca4d6c8544eab90621834bbd87e72f9e1bac346852b28ba3aaca3894e32aaa1204b7051cb8dd61a348e590191b86538c6af4ddb8fc61e646ed4d458fd61bac34685ff256e4eaca715473a1e211dc93984c32e861c7c79253b39d32429a742c7770a02130aac9d593104946a641283cb08ee50ac3e78f0b235218bc3188e85094e478c96093b29d0b20941e586eb1d0a0a2c9fe94729d0b3a1441851a9904a4c14418828b23514ece20493b2a8e70a2c97896a31dd2365426294730cb9466695184770f9e1c54302919923763b9c6a29666a50b365426294731cf546a641283cb0f9e1bac17c8ee923524a14a4f92990bfe353c816555f905e5becaaf977c9b5736ac79f51e7880a4b44ae954f1a9e2479a95bc5ff256d4fce9f992cca93f11dc37983cb1d7a478c7d8949f085e5174a15507ba0f620c2896c27d056a4394b6d503b8bae3fc481d4d75a4e636fc6ba8e12ae1b20a428e91e72bd95ea678797a92e1a36eaa7bd4f7225a44ecb08910b1c824534809507b982e41eaad3c8312a2a12a42e78e5f0b6a145c9419281081a3ca4ad3957b0ae615e4301878b1006505441f4d3d90660a2c41793fd024a048c0c38d3c99ef345cb2b55a7895220c428b85c91fe2569a738c5f7209d3556022939cab4f20c424595a6ab1b2a1451a8a23217a567cac6568d90621e4c30686eb2ef6054c8b3968d090e4e9484c86a729c635342048d55104a01dc0d692f7240639c496a812519ed48666fe9790a8cf2a14a3350f5904a26c496490f4a8cf29b48f0546588e2519280dc64b25495cce9db83cb1fda5ccc80d51f9877213fc8fc9622a847567c8265147905e12a48118d37077213fc8a384c105b6508a8d6c5b50a4a1a343f591ad086659ca672d3af19c93cee20187e30a52129c79d847710620a2ca3392190c1e1dbc3578ee30b7213f42e391929a4b032c06496d8aa4b407441289b12592578aa36c77f25b212ac1db8825283e38dab03c3b92c0d52d6419828b2ebd41ee4178c051dda496a8e8c82923a2487c83d50d59066054cba54fdda7e23f72727c8331c9e20a41af8d3d21aa52d2708d6451c2155ce9eb921527f2558480e93cf1e2655cab05c82908fe4744b0585d728d95d7641495cf2eba4702ad3d2252b4d578e5418829146a288caf1540f90521014afc940f2a4940f66df91e7207934a66948d251a42))) (q (q (ReplayFast.packedGroup 6 0x3f1c2568f33284a3edc95297011f520ee487896d11ace4ed44d84fc7905a20a45cc8b37010a5e148ff8a35144638f480e976f28ce2e14558882f22065de45d08cc728ba4df480f9543260e567478f877f08ee1f3c60182531f8e47e468c8717288a3dfc8c580cb0fb650942dc95912ed25caa6cec7b30f6e20a40a9882f08ee1f3c36c86cf0d9602148ff8825079636748ff87b30f6e1eb441488310516054c41784770f9e1b6436786dd0daa02148d492b7266237f4bc897009b3b1dfc85b97011b3a5e44a878dfd095a49ec8fc8d74a66320941e5927b26623ec493994192e8646ec2618d411ae94f8674c9718a76f5ce440287ff0db21b3c36e882d04a620a40429785104a20bc0429393198e51749109393105e331ca2e8825079648d43bf903923f2346438b93e51efe5adc74d87db1ad9488625691e31e6610247db92211f52136c9db4d6da98e35b2b9cc627105a094c4188829010a5e148ff868d0dd65ce40a982112b2e0a2c9f09549105e3e6c1ae84770efe331ca36945d21da06b471b951f2f223edc2569701285656d43d792b6a1db20bc663883106ea0a2c0a986eb104a0f2c87684ad094e478c785946aa1db0f2c4178cc70efe1a3441890390e2e43b490396a51bca0c741719072ae731bac55891ff146a20a40429785144638f480e976f203e550c5c297392b3a2cdc9be9307105a094c60b883128ce5d84964927d26363e2c0d68b9914da3c7c9e58eed04fa410c6028e6b13620f2c881977926f62e849f19119095a5a74ba48e3b2f8a3cca9f1c829106220b4b9c86270dd65d849e591ff146a02145589785144638f480e976f28ce305c12992c9035a2e64536827d20864f8c6028eed170a4df480f9543260e567478f8b3722065de47239133271247fc31383cb246a1bac3468dd924e21e64b4a95c317322e82938d271276a19ac75f904b21b23f9a9bdd7432d463ac409293150c1e39448b44e6b970a288c71e8a35203a5dbc9be901f2a864c1cace8f1f1ff62cdc5a5882d150a567cac6977924ba391c5d0913322324e248a0964522e14f8e13e90ab010a3e2c93e81ad26364b94a06941323865e4409293151ca2371c8b481cd261e517430791f107920edc32d93e328420d9493c50438d1a189c5118e3d203a5dbc80f9543170a567459b8b4b0efe331c4cf9043220645dca59952f2ef21c5c39487db0fc649747238ba11cd65b444d883cb258240e49bd923525da359c73e92a50c8248fab68cb851c7a5dbc9be901f2a864c1cace8f1f1ff62cdc5a58a852da25bb48a48de72ac24424882931120454f2e5c28ab110520214bc28a231c7a47fc51a901d2ede4df480f9543260e5ce4ace882d2ec22e6478f81ad10624c6c3468b37182e519c4178c0308ee331c88197791742410c8bb917929661c5c3f18fc7095a5cb47999425254a50ac1dc92f92d3a341ca3f91189f8f47fc04288292f0a06b46639043170a2ac45118e3d146a4074bb7937d203e550c983959d105a2e6478f9467150a2cdc4cf91032ef2391c8998ba1169654bc92e877f08ee4b247fd825323f240e4a2289b101965b44b8c96ed22923a64ab093891f8e44249e59696a0874b94821945caec32ac48ff8a3510520214bc28a231c7a4074bb7901f2a862d2cb9c8b372986189c6ec8ffb170a56749be9307182e20c45428825135e0f2c96c958d246a497499191f31c8e5d844178c051dda44cc9c491712c8a29b49905039a3f24b641e586eb0d1a189c9608dbb08125bf481c8e9b1c165194a1290a6aec3209434686270f9e331ca2e904b26ee1f6c204842b24424decbb05739ae7220b44188829010a37440a982110516470c93f954906ba374c98d930f21f9374e416828b0422054c93f835d2a9202148e1868d2f0a20bc8ff88250796374c41283cb105a0a2c108815324fe0d7404292c52a92470c12987b90a5214aca718da32ad60214bc292a3285a3bfcb5b882f0f9e46ec18485290a56538c41283cb105a4b1434684772cc63af46878ee8acc714a429588250796598aab5c3032ad63fb4bbe805f227e34149f9945c9ba746a46e98309254647fc41283cb105a0a2c108815324fe0d74aa486eb0d1a20bc0429785240e458c38a862f23323af47f787992ed5458e9518825105a0a2c108815324fe0d74aa486eb0d1a0214bc2882f08ee1f3c12992c122c61ebc94286c729c6559c20496fd244240e46fe97192f221174262905d1da94a1618492a3104a0f2c41784770f9e021495b9285284a5e446fe81af24f646949398ce72111458e41292c10d1a20bc23b87cf22c64bb26e9c3031fda0c74bbe92711ba65e6468a8d19240e59cc3bb877d1d7d5e661e5913f0d1a5e626e8c68d2e7220bc3e7883110520214bc28dd1283e436c8bb904b22f21c5c3ed87e31b2e189c4cf8ead095a478c799942525aa4a946a7864f25d93ab65c28ab110520214bc28a231c7a47fc51a901d2ede4df480f9543260e20b45cc9467220654bc6c18f1f24fa4b24825882f22ee300c60b8a851d5a26c4ab4933b1742589469f878d1b2934fe0428b99105e4a8c37584771806094c60b8d3f1b2a51142808e23197546a641283cb02a612b46d1950f23524722903c82f08ee1f3c68a8d190e2e43b4b398fef2d6e1f8cbb58d431add5daebc88dfd2ed6465c9034ce78776130a942c3cb250a) (ReplayFast.packedGroup 6 0x4be296cca2323fe28d48815739a60a20b4816c123024a02149935305905a4c14816973910524b640429203281a4ffc4178f8b1e023ccc0d694f71b82494ca2a502d90524b6498280851f160494a7b882ca5b34c1441480852f0a5ce441292d92dfa3ccca12902d1e02494a816c82f0f9e1c34816852b2e015bf641686ef0fce1a3425696fd024604940428e512032370c0a8908d1d125a4ab7ec82f205a1dfcb7e91f91f454066092901924115c5e1819717063e48aca4e883c9f270bdcb8b8f92a60b5ce43f3868d23fe20a404297851e1e2ac451a8a231c7a4074bb7901f2a864df45428b4b260e5dec3c9860d260a20944d892c9035a5a14acf958d14da56fc789936f2e7220a404297851e1e4c144129243215a20bc1878ed710525ce404297851e1e4c144129243215a20bc30687932ef61f9c34681251d565a9c9bc882d24fa472c98a8dc71b765ed46a690b5246e43948624ed79c965af476b939ca6df2cdc9b086271ff649741e683c323ca375c793936f1732032c988938d2a1a5b7ca6f92152c8a38fc5d095c31bce423c60295fb2212267c880508fa7da423c7a450ad8c1a1e4c3f3868d0e1a42b475590990db24d1a921c8290d1a3c3c98288252d0a06b430686eb0f261f9c9218829035a1f3c38684772d22594486e979106065cb4aff8d43061e5a9c97e5243905e09f418793fd0606049486e82c525ca054c9218f0d225a08f436c8f54a60b5dec982862f24a953de72895c0ac2749f4b0952dfa5be53da813c309063a0c0ab9cc831105220b4b9c83252e0a409cb9c8831064a5c1441688292bee4edc6aa93dca76f20b4b9c88250dde20a44188fa5105e11dc3e7973f0d1a0c94b8292d90efe4edc36e92771a3a346c9615277810a5e14417877f0f9e517493b8f3305f250948789700a04f527c93e95c1041e394498a90471b824582a4fc0852f0a3764416868d10620c94b8288250dde4b64a4f8831064a409c4168085215609f495090470606084c0a8805f1dd64b148e192ff1d42097c8f89279046e5b4c88b549f905e1f3c23b877f22c212b4a4f91f90d9a1b7436d842b2be64b0c8aa83750a524f943e390b71e764632af9d2d90d1a20c43e784770efe57cc3bf92d910620c94b82882d04a612b409291f91ca25bac13e92a1208e0c0c02f94faadd71dfc23b87cf0d1a20c49db96eb27f60a340ee96fd1dfe4b3aaf9d5f31e0214acb75549f905e1dfc41292d90dde20c425691f9293e0a3441784770f9e20c49fd81dd1dfe3de488b904f2dc24552a4fc82f0efe11dc3e7931524ee370ca4f5161905e1f3c04297851e660be4a1290f122c25c042fa945ca59f445c967904eabef409c0428153042248348e195492bee4b1293bc825105e094c04284ad024a4c547288dc300be3bac8aa92772e323a84b5b944b1e0d4ede41787cf2dd6370c29593152be55bae41787cf2dd555ce5c291f31742305c4189171229255cab9cd739100a1ffc36c86cf0d961b745588829010a5e145118e3d23fe28d480e976f26fa407caa19307105a094c5c28c171062519c9db8eed04fa565c99092c924fa4c6c7c581ad173229b48ef8829264220b493e80851f1620c49db827d2e7220143ff86d90d9e1b54bc2830f259a4ff4b61969d0606049498a83c31ca245a430782b31dce439433486470c8a3ea4a3290c51b7e35646b28ecca3bf2cdcace91df27263c7cb6889b126f612b4a098d672e5a3ccc9da831d28fe3ea48818fb72ef23014753537b944638f480e976f26fa407caa193072b3a3c7c8ef8b37079648d49bd969524420f2c91a8477198e517481c8d190e2e3dfc80687db25124a54a1585b91cfa3b8cbb4909ca443301488c8ba122065de2b68ca35144638f480e976f203e550c5c2959d166e2d2cacf958d2ef249747238ba1133e5b42990c831105220b49db95971dda5ce440287ff0db21b3c36586dd15620214bc28a231c7a47fc51a901d2ede4df480f9543260e2d2c1298b85182e20944d783cb2b1a56fc6c196c3166e3fec92e932323e6391c9909393104a0214663945d24424e4c663945d0efe20941e59235207247e468c871727ca3dfc94487db1a4e35b2990cc0522664e248b8964523fe20a4042978514462ac45428a3514da4c82b61c27d105a42ac042830f03aa4ff4a108303024a048c32d831d064639448ec860f24164c54921805f2d86470c97f83651a0220f29dbd73910520214bc2882f0f9e4edc0a987b70f6636740d697912e014ede41787cf2e7220143ff86d90d9e1b2c36e8b4b170a305c55891ff146a20a40429785144638f480e976f203e550ca3393b725922e645368fc710524edc0429785105e11dc3e79739100a1ffc36c86cf0d961b7436a8ab1144638f48ff8a35203a5dbc60b883128ce51140429785144647fc51a9102a88b54bc9c98cc728ba511425691e31e664bc4a1292d5254a5c046a6864b07721eac7499667290151164178cc728ba20a4042978523fe267c3bf8b851562288c71e8a35203a5dbc9be901f2a864c1c4168b991b063c7c96484770f9e300c1298a8523f25114417877f23f2331ca2e84770f9e0f2c81c92351a321c5c9f28f7f22c2462cb5b8e9b0fb618fc2dc8e7d298e500aa22c9b12ad24cec5d094451976032c9f092d49f8f2cdcace9393198e267ca2e91032a5e5de492e8e471742)) (q (ReplayFast.packedGroup 6 0x4cb44178f7d0f9e20941e581130516513c77486272ab253e42c59298a1ab43544164e15a4e651da86ac82910623efc86a93952b2e0844129940b25a93efe4148fbf035a38541338ebf10664e54042882d292a3c84ae0927d1b221a34994820f262a5c549335531aa6244627dfd1ff010a20cc9ca882526523afc2548f0f105a32b48fe9339041e5e8c3f39315105e3d347df95d09e473c8c8234ebf9c2a20c41929705272a20cc2928085105a3c8c82381132dde3984ab88f2103f64ad2791c3252e0a20cc292964b29ee3984bb89750a08f12a441980852a5a0c94b828525104a173c9948cad2ae23c8465881250df6411cba894cd105e43c48bc96290f9e5adc79185a3100e200428084fd24e63afc77184031aba3cdc8514e159c2a20b2890d0f11dd153fe8aa94ff1b7538569ca8829010a385430691db104a49f4890882f203e0664089831121c2392c6dc92e32cf23ce280fd1ff146a3854414939523b626c4bc4901f1972288cacf901d150a42f4a90911d260e02149e0967110663c3c4129121180a20bc0d6860d0fce1e4c5a592e31d624bbc1e68ec91e565afc70295e5245e3ddc75093670196033c0668f652f6a36fc8f29001178640b46e7900504d65ec4ac28a6d05f64ff47899279166e55e475191d325d559e6b3c92b49d3b18343f3879325de357e7648d5ea9031a3484c512190665b5c8bf8dc12242345a96ac82f0efe4b5270ad395106620c45cc8e1529022cdc8ff84a91ff6305c1298b4b146a32e4542882925e23a7484390ab1e723bb418883071fda0c8c511967123f238f4bc1901f223e4494ac48a6d23c243d4b388fed0b6a12a41298829010a1f3c99f847720a25c64b548cd303024d6cbda817f289202b472d50f5980a43d45e18f951ed657bcb4794b72af156265a58ffb272a20cc4188b991c2a520459b91ff146a32e49788e9d210e0c445118e3d2f06407c88f9125095247e4b388f391fda3bb404292e3203a305c41289af2b12173c1e593252b3e2f0c8fe8eb128c21a5c2ff95a31b7e54744cf91590b4638acaa68c052d1d43d654291ff1c7a5e0c53691e125922d2c7fd8b37146a32e480f911f224a408c80e8833272a20a499497b5133e26c487a90f91a4e555cadf925d24d64e446eb90fb1c224462843c08525c6094c417933f25aa066409d9086a5ab20bc23b87cf0b6a12a42928d1720a23ecc96a942b2e0256d48aa85ff1ce2367c6a68eb8a90316d42548525010a4bcc97192f11d3a0c3c99591f9105e192c31b86470f9e11dca408ee70bfe599a70ac085024a048c99391ff106238549ca8113010a061c0c297911066060c8289671105e09f48a38eed180a2d2c51a8a231c7a4074bb7901f19722cdc88f8ffb224a094c09281231ca2502c60b8a8510524ca4313899f2bd620944d89461259249f4a618e2b262a433492e91691bae183c88c8a6d1dce2e8433786692a7e4e44877505184a6021499f90509c2b02149ca8187030a5e4409281231ca2060c12988330a4a20a470a91d91cc24ca4412930f24fa584c98a90a119e63ee44199329104a094c2928829010a4cfc91890a9015a41a27dcc82f21560c3c1818fb9057e0b0caaf8e9919b641940ba8f8ca72b2e644168ab110520214bc28a2323fe28d480e93951066588ca8f89af2b1a209479981532a1e5e3c73496332b02549c10892c5105e300c12f84771f4248ac18f94cd05fa3b041848b3707722e144cf92c69f433e844195623905a2e64091812523fe12b441493951066054cbc78e69106202148e18ab1146a5e14511901d29ee5604a938825135e20bc601958d08ee1dfc5c29623133e4a5c417877f08ee021409281231cc64b1412f94f7104a56043778253095a58cc0a98f932e2e43c47c191bd1c0e017c84697191d42512c78386d71d0e3d948488df121294a5e59b92c6aa0f20ccb198153010a541c141929706b656f467c883ca58f38f4bb7901f2a86467c9be94292b3e4b1c4188f75182a20a44198153150a459c31394c5204619a490a95a3226655a49704df19dfe37c2970d13724263cf4970578fa72a20cc414978f2a3e20948ed8831296a20b29e9ce2d22764f4c7eb578f905a02149ca8833289e20a4a93882f024a054c09195951062476c412927d1f065e3cb465615a42a58546895395905a4e54a33808510525ce47999425260a5e141298f2123fa32b41078f31166e457c7a7901b105d3cc65588829010a5e145118e3d23fe28d480e976f26fa407caa1930528ce592c4d7958d28525ce4536959f272a3cc460a8b992b023c845e1925b03f23ce292dcb85105e300c7ba925a9e9f075479c830f1e9e07cc01881eea4b736dc54292c7233e496c6c58ccea72b519c4149739260a20c44168f31864a021478097052ae237048b05467905a519c4149739260a3b960428f3323fa51246568697041e1bec7a58ee523b60f3475088251e623e2c9ca5467905a0214982944f170a305c4188ab110520214bc28a231c7a47fc51a901d2ede4df480f9543260e5ce47998197033a4c145e1946725e22e64a2e8f39061e337459b959d2e0e48549fc8de72ac24f3c96c9436a8bb305c5588829010a5e145118e3d23fe28d480e976f26fa407caa193072e723ccc5369425260a2f0ca338a85105e300c3e78477198e4a941dc83b725b25174a978e011ac6) (q (ReplayFast.packedGroup 6 0x9f4a3c80851b9648bcafc860f1f16548c799816502c6065c6f696fb1f0e4c3c7af8e50a69b5ed42ba847f269a51fc88192ab106209f49cc93fd166e2d2c55891ff146a288c71e901d2ede36c460b8eed1bd23014bbf9543298641b471c8ffb224a2e645368b852b3a579cb239118aabf2f0cb478a6d156238f4bb791032099591eb238ba0ab4728d45118e3d203a5dbc8368e3916963fec89288330fd614746d88825135e49bc2eb83cb081a567c4cf8ec72f2634a4a9a84850bfe550cac995a317865a24b47539984a604940918e511f1247fc2568de9180a51e441987eb10624aac13e8ab10a3a28d45118e3d203a5dbc5a58085264e1a34aeb92c92732557c7fd96b3224a49f45368a23146a267c8818b851ff62cdc5cc88311dda09f460b8e3d203a5dbc6d88b4b2cca550ca61959d2bce413492e91f31a262e84899911927124b5c8b89645228243dc54189b12e665d04739527d824a048c728922f2bf2183c93e96ccaabf021409281231ca247fca3c8833095a4c9caeb930f215609f418781d528420c0caaf8197034e4104a7890e519b20acc8b494daa9e347fca3c84ad27d220ccaeb868d04a604940918e511f121fac28e8085209650fc3ff8805256e53c41299479010a479c8628e991e49575e34687eb104a40c48ea926f0bae575cba0974f27ce4b026f4d2ab106209f46f493fd166e2d2c55891ff146a288c71e901d2ede36c49ca977f2a86530c881906d1c723fec89288330f9e094ca3c87eb182e14740428ee925c6416c392945b28a220cc3e794790fd6147434691e72f6951465e19505042a3fec59b88330f9e51443f58b991562147480e8b4b201629b48f3904d2b6e49749738dd72646102c6898e9327f236fc8ab956107724a94a128f3315065a0a9cad2ab106237a460b8ab123fe28d45118e3d203a5dbc6d889af2b3e54d4aa18b4b04fa4ff459b94c320da44749838825106651e4937945123aa4b045e1851d0fd61034694899f0796175c7fd87cf1732402c0428f391dd24e548fe944925e25bd47638215053a183c2ff95d32666568c0b295e32d122a0ca1c95e7170a58e26f4c8331bd2048c092947928a2021441291d524de4b0499352aba3fe28d45118e3d203a5dbc60b92ab27323efca3c88330fd62e6441787cf10622ac428e8db1201602144168b8504a64b8c9ef8de910594f7ebbf92f12a864a8c98393df150657e4b05905b21e21c5477482f91a0e0c8c6bd8bc3224e3e5485e8253105e11dc60191ff146a288c71e901d2ede021405b914f14da4db4881904d1c0142f64d8959f217a48cc5368d83180620bc60b883116963804a798c25184e2cdc174831503da37fa6c6cdbf0bfe363495e4d7b906614743f595f928a235ec6a287ff100a1b646df83c327d2197c8f186790cf6102c908505b9066416c73b869723f94f7e41892f125460214971825328f220cc3f5882f0f9e11dc8ff94510a3a4c6c0b281631e6650940ce93df1f663b0474c855b0aba155c1dd908b20225c048788ee91bda3b1c30783c91ded5c06419882f0f9e5c026f4c833024a021409193270d1a47fca3c94511a8a1fac3e7851d1cee12b412991e71bd2386ca3952ab956247fc51a8a231c7a4074bb78db1135e567ca9a906d2a864474983883328f22094937882f28a247549608bc30a3a1fac2068d29133e1be4818847718062d2c042882d170a094c8fe8cad042a083c95595d31d264c548788d692b46512cb519689229e56fc6c18a6d26da43dcb924fbfa3fe28d45118e3d203a5dbc4178fbf27324b24a3c88330fd62e643e78c0310622ac428e8db11696402c042882d170a47441298fbf10661f3c23b94790a3a02142eb8f4323fe0f2ca3c85d7106649bc3e794510a3a548c97b84ad205a3ecc8cb95e89e8757b47a191ff079651e42eb883324de514404284ad024a048c8cb95e9264d3d0e9788f431d52543c95193df016a51c476051d19362567ca9a9543260e4cdc54191d12bf242f4a4292331b0656fcaf38a6d1e26537c4cf9533228a344c89995729bd3094ca3c88330fd61f3c8ff94510a3a0214256812502464c9c7288e771af63514a1f90f10dba36fc93994731bd24fa41dd8f7f2e864e8c7118fe4a66f1f3c23b91ff28f2514428e8085035a548c97b97911ac612b48168fb31a8a156c2ab9336abd34b046bd8ddb2bae5dd43ff95e89f7f20b49cad4791066147441287eb081a34a4937945123aa4b0437c85d7206211dc04291fd195a085410792ab2ba63a4c98a90f11ad236fca8796a3256551e6a3c8829272a3efc86a8f7d0226594ca5d882f105a054c0cc80850226064c0d781a50422560496296d704be3e8488d5479a1aa3efc4148f7d29ae476c4124f7d905a3df4a3c91ff272a12a486a8fbf10520214129952704225e34ac0882f258a209477a84770df6173c72f9515086259c49c3877f19ee36fca9d8e071c3a39c27bed3951f7e4354a3c882d1052549c4178477095216d474a8d172ce23bd41088793010a513c96286270df6463c67b84331ecd51e69ca8fbf28f220b4a29c08504a65e34a299580a8f343547df9395105a59c41088f0f010a513c96286270df63a7286ac8291f7e054c41890d52e9620b286ac82d272a14947df883121aa51e48ff882929ae20941e58153022602140cc81931bfa094cacb821119aa) (ReplayFast.packedGroup 6 0x452c8998d3929ca38b2727d3290422094ca05933710620a2cbaf9479010a47fc2568d8f295e393c6e685752e824a346fe8e0b284a5e44b6395f52d8239746de90a9210a332c74c8f2727523a8473293b09c9f12b4a579479265220c414593372ebe0844129940b024604948f58e4f2bf220bc3f887df1cca358623b8577010a4b446b090c51f664ecc6b18e850b765bca8f5c6270422094ca05956d1ce647aa6b0c5771ac24312a57d1ff28f24ca4418828b266e5d7c10882532816363c9648b4b146a288c80e93991562550c8058a6d1c7a5dbc54191e1246656fc5cc906d223a4c1c60b808525ca52e486594e906ba20bc60194af042251e4145840d1f9a5b9aa57c9b12b3e3c4ca6f94392a664c8c83c8b372c8a3fec3bf94af2dda47e44cf8ba124322e645a591011c7a5dbc8f092332b3e3c4ca6f95332c2a44cc8118b8522124b7a90cce0b24324a3283cc371042255241458085204e4c3c83c922b19dd363e1088825206247542eb83cb081a5d9421786db0dae5b9c6c7927b24e636fc7098d49090a3dc4773527b9ad6399493d4d8f8bfe363c73d56e7aa525b9cbb3533790624cdc699882ca43f51e4042921f1fb934ce9948085289e4ca41088253281651e43f5851d051602148ff95d7240634cc6ec91ff26520a2c69994790a3a1fac04295d7240657e4346821104a6502c71493fd05f24b1497896a3105e0c543e7960b2aaa36341e18da32756183c9058deb273a00c405790851aae422a6eccdd90c4e4a74ad2960b0bb2170c26d84d90f96554294ec6271bb214743f595f92f6a3ef43cc878d09b6135c370929c9a6751e428e91ff0fd64ca404295d7240657e4346821104a6502c3138f7b256e36fc6998fdca66f20b49948085289e4ca409181251cc6094ca0591ff095a51e43f5851d10620a2c042868d2bae189c95b93372bf24aac6ec868d1bb658d2955d56d1b9a15d49468e0b276237f4a128ea12f225b1c6f596c11cba36f47938ccb211155b6256883105163bc6bda8dbf2e8647e299bd3292b2e054c99b882ea65347fc51a8a231c7a4074bb78db128f24ca49e189b12b3e54d4836900b1de255b4af7911d260e4aac25485c91a960f243c99225106651646818b4b17323ca48119113269635146028bc322be2cdca61912927ae267c6f4925d1bae344c9fc95fb279e2e845c291f29de320b49948ef120594ca641692ab10624ca487994eb1ff62d2c59b91ff146a288c71e901d2ede41b46d8947910665dfc88f912517322f0c68185b52016094cae989b12ada57bca6197750d2e1a4c34a8f89170a4b54ace827d2bce41ec2548d1722aa4f1a83dd14720f55dd69558831265243cca758b37169647fc51a8a231c7a4074bb78db128f220ccbbf900b2ba626c4ab695ef1ff641b488f91251786305cbba8eed1ad220cc3f591ff1a0616d4254851d292211dc3e7877f265e52ccb1490511a2e36ec6a18fdb100214047db840b207a485c3748e929ad33014b47899f1bd15dd641987eb0b6a12a428e882f25aa1dfca59962920a21ba437b88010a02485c7db4f7b9ef64fa2ab6ca351446567c71e901d2ede29b4ab655d3a8f21fac28e808523fe49bc37c92d504fa574c34b91fcaba71be42068d030952172474995d32eea12a42e48d692bb23dec69d5775aeea510424290032e993dee7bd91f8a9d751e441987eb23fe340c2da84a9010a53ac8f692f10d2e1bec951830f105e11dc3e78d432d523632879c82d024604949948085264d4ca6418947923fe4aac68185c91066147451a8a231c7a4074bb7906d1b622d2c8059329101657ac8d7899f2a6a10d421986d721e650148bc95ef105e4474983950d2556060c41891ff28f21724419851d101646bc21986d7086a50144178eed146a288c71e901d2ede36c499485b52bd654d4836900b133e43ccaf7911d260e30148bc8825259226c460b8d03169602145cc9409105a2e147cd82532d8e32ec59b959d1ff6451ca6195e722322e848f9925d14da3e5aa86d3fd166e3feca618de924ba375c418882f1dda301460b85b5173254344168b85228e54c27dec51d0fd657e473997b51dce3dec7de4de9904a4b244d88a6d1f2d32ee417830f03aa32ec74b52aba8f247fc51a8a231c7a4074bb7906d15624e64aa1911d260e4aac9e189b12b3e37a47418ee51d0640b44164ee5905a2d2cadf915f1ff62cdc92e8dd7173254345e1947910661fa40428d1327f2379c7728a831bba5d6460295fb156251e48058a6d2d05457ea3c848b1066457ca7593530d2e4bc4861915cad4f176473e4e83a55651e44198e831e1e1e4c24587e90a3a5a9c78c91532e6a183434686eb1a8a538c74092a70ffe5a1ca40866524e61d946d28e7d107e49b4bce4ef1a3fe51e42458793095a3bc4091812510663a0c78782531ca220cc3f4851d1e325cd43068f890d1a454ca7187ff0eae5a1c3328e811b5537a651a8a232b3e2ac471e901d2ede29b482652aba55620b29ccce3d2ede36c45369664abaf20948ea95d724de129c96052aba3fe28d45118e3d203a5dbc8368ab1255620c413e939927fa2cdc71c8b4b1ff644946f48c051dda305c6d8977f2a86557c8ff94791562305c41892ab1dda37a4602827d27324ff459b8ee92b463ce419192f11a0e021497188330fd614745118a350d1a4d3479c90ab1062))))) (q (q (q (ReplayFast.packedGroup 6 0x51e4042882d1e464c9ca4f973f824a5cfc72993151b864d52a19d337286651e4a4d879309163a7c9485433a86620949f8949b266e4fb441994d72eb950cea3c93f10aea526c99b811323fe50cc6fa9280a7e351e4a4d933702264fc4188879309163a7c17d53f1a8f220bc9f8958e9beb4b942cb8df4a7e320bca3c949b266e044c042819927e24644947883323b62094a6b882f0f26122c3f992a725d21d742028dbf278220b2947d47929361fa428e9337105e46443c9848b022602140cc93f1254e1d74ba693c11059526e416949b266e044c9479293170a4bca949d33725263354a4d947923aa535cae752f3a66e20c497991ff146a20bcbbf82532936084499b9479252633548ea96b329ae4cdc9498cd528f2044c042819927e20f2c129949b04224cb420696b910620a2c28b9089077648f40898ee8a47b48f432f8eb12cb619a47ac86050d46505c96d91b2aeff26c4b0f808528f20664a4d929319aa4754bc4977f2016535c54182112b6e29b48f095ef2b3a2cdc5a594c304a63fec712911f224a5acc9648c03182e267c66091072a2e4e0cabc925d264647cc7239133226e484c720928b1ffa5394a0583c32046570c5cc8ba0a817094ca4d821128164cdc41892630516044c77452638cbe19bc8119262ab6f094ca4d821128164cdc418947902264a4c66a91d52d66535c14585170fd657e477495b6a93747fca4d92931a0651e2a4dc82d29364cdc418811306224bc2a4dd33723fe51e4a4d811310664a4c41785170fd657e43e79491010a06649f892e32242416c31492e721e259a42058ee90b424fa4767549ba8f24cdc9498cd523aa20c40898199010a4bc4188882f2d6a526ca449448a5274cdca3c8085252647044189293105a4cdc08992f105165bbc191808521ce4b94bc2947903324fc4a2782111dd25ed42bb95f92b664ae424283591d7a49049878f80a2434b8c82d91212b6d4a4e949882caafb4974abe52939066021499b90e725ca4a4cbc2883102260664a3c825320625694313824325e202cc09d9088ab4b4cdc042929323fe51e40cc883125e65e1487392e5106640c40da811324824fc4ad287eb2bf22e647fd8b4b15622cdc51a900b1506389471c9125182e49cc93290bf2f965ed4b2d8bc313625e24b0f8a6d2ec64784aa1923324ba2e14abe5273a3fe0214a3c9337033220c4979978521ce4b94419903104a61facafc811327e256947fd8b4b15622cdc51a900b1506389471c9125182e20bc601877f24e61bac37c8f89178626c434b97892c3e430c536976323c2550c91996992d1d55f67fd962d2b3a4854abe527384a639ccadb8ee71fda228c2ff8e9b24e60ee484f80d1196a4224017813b280e0c02818c7eb2bf2044c9f895a5104a40c437c8fdf2f561034af68579246a18a49788ecf0276116c84452358df20f2cb2d92351d361e6485f84d7099a0ee422c8e7d1c1220bc3c29746a66f47fca3c9337278620943c9848b26521fcc30697a90a2e17242548d03244a5d34334882d04a60844b59940b0cc95ea641697a9266e1834a3c91ff278620943c99329010a094c108940b2d664bbc3329203289e19b43358793095a04940918f1928b61da470696a71c153c6678c8fbb0c1a1fcc3c990991ce61a2c9d2840521fe1c44abb9574a4073d2c9e087f30f26122c901940f231e3fc47ee882f284a53a470584d923d15ea6a3c933726525ea44169329010a08448fe57a99e325ea299bc82d266e4ca4042821123f94cde41686270dd651e48ff93371a0612a428b932910620a2c714975f1ef647fca3c932910620a2c71493372ebe340c28b818723d656c4afc4f7b9ef648e410895f91cca3cba714ce290c4e1baca3c91ff266e340c2e48517265220c4145880b0d1a1fac96a91af256e565c3668d6b2ada3ef2714c82d1c521baca3c91ff266e340c25485c90a2e4ca4418828b1016575c34687eb235e10d436d91ad256e20bc6d9927d1de138a69948e29010a084496288310516409c37593370b6a47fc25494792ebe363c987826b1a7a4bc4b5183152f764cac7cd90cf06d637fa995c5b509524cac18a808504224b14135930f1c520a2c81394790a2e59fc72b8dff0302552269ec08504224b14135930f1a7a38a4145902704aa16d425494790a2e061c0c281832a925684bcf8fad06ba3ed49d9883d1f4e15ec8339308a66f4cdc41653d39e3a4f4a99bd329010a513c994821104a6502c99b883105165d7ca3c80851c9e4e646b084ab094e4e9431395931a0e4ca4a3c921f1ace129c25593a51a3e349c968903d260e5a1a6b3cd672f69564e41295930bae0f2cbb2860524f632fa983c60523c53af641291d52b260f2c36d8ebc9ac34e6472793290422094ca05933710620a2cbaf9479010a47fc6c786271ef6341c31393290422094ca05921f1e5e48e2683cf9b1cca433cafc836b06e24bc49878ee905f2341c9158fdd2b6d48e691c97b49e5f094ca0594792bf2509c3f887df1e5e35844175399969647fc51a8a23203a4e64558954328f2402c99b8831265229b471e976f05165d7c54191e1246656fc108825328162e64836911d260e305c972851b2b5652e4a5790cb29d20d7425591e3105e300cb738605277a10342028ee7104a26c45c292c920f248ec78f8b371ce6549492e95db1d6a3e144cf92592dda) (ReplayFast.packedGroup 6 0x450aab7cbad175e408c35c86c123f20ee43c2956e9ce7189c3758e7323dd450e41694331056450c2e087930c1a4d8427086270dd63b9c335866d23224e1c41785d12a4e183437587931056202c7e7868d2bca3bec2db8daca70f4e1c6d7947ca32320b4a19882b228617042e8879326c2138431386eb0c1a3b9c335866d232220bca939433105617042e891430f264d8427086270dd61834773866b0cda464440590e2a32346449c38f11254d450e8a197031059438e98d8079105e0a2c1ba94331056438c1af952704a6084478d91652a8e4c3c74a96cf062252ac7b981cd23365e6c8b55143a28620b4108882d204250cc41588310516425c1ac96a10b2244fcadc825300f25bbc9ad9433105611dcb3f930ca28720b4108882d106250cc4158375105e0d7c8a192e50516425c03c931b2a4e094caa3930f1d2a0c449a796cf2a8241fa74ac6270dd620ac45e96710b6a4d5c9c0846b28ee3a5426884cb20d64802810d433105620c44168f1b204250cc415882d10623c6c89f828b0dd6189c87182112b8e5a8498d807904a656e42e885890d9a20b4a19882b270e189c3bf84772cfe3ed47e18fa9019a033c91186531dfe497c85d812d06b25bda810c5b52041571e01b95c7272e45bc3389642a27f4e1c31385d10b8222f4b388d170efe16d423b962909a2133cbda913f247e52f476287d31ac556b641585172b59518ea19968b2be2518a666c82b10661494405936b199a10cc9ab52a79b5e4a9a82bc80920ad40be018902f2c5d518e6fe94629f874f649864e199c323f0c8635637a86620ac25485b52c6e0902a95c82b095257c49ab8b990a4a4dac21990b92a56379c89b9377227a3014770572390561494b9187cf26ae4dac21986d71db547fe07a96009abf183432d83c91e1e1f9c6af51ed8df61bac8f65565a8ea358aa19d4332aca20948ff88332e0620b28ffd1ff286655944128125024653dc41651ffa3fe5ab478794790a3a50ccab2882504ce5c147f8882f09f61fcc24580851e9a3c046fd9565105a2094b56943328f2592cae0933d041e5af26fdcdfb230e102c1e68edd095613d2ab2d70528f25ab47f8882f09f615d42459433010a175cab292831a52103494088331e06146c1419633238656f48699507043a086cb6e93151c1e3f748f1922b2cf652c2b82d4332e0a20cc8df9703105946feb82883328f25ab4a1988252aca46fc7348faf2976563c4174fafae0a20ccb5688252aca3ebc1418e0310593ebe41680852e0a20cc8ff96ad104a46fc7d7950f105e11dcab294331cd258cca3c840d0bae1fcc24582532b0208447d082492cbe569cb3d825f1d963ccc0b581692456432c775831f21e250bca6690b11b824acca94974c9f5f20bca3c91ff104a175cb8288332d5a0214256812502463ebc72f8e63105a20942eb87f304a65604b2f967b258237dc7615705a8665c1486196ad283a51e441690072c955af604281ad2d7a515479950c3810a50cca9694792d5a20bc38690c32e0620b2b82d70528f247fcb5688252aca147494085d7010a54b42458f1528f247fcb569565010a54b4256812502465c4cab8882c9e2b3d3478a8ec7077e58c441686fb1e415c16412970528f25ab4b1d80852a5a1fcc417870d29a636fc8ff83bf28f25ab4ab285d70916397c76384a9095a12ac7f69160ae0b47fcb56956528f20214a19952d064a5c1490697731e720494b7e975aa41b58ec4179191218648347a892a3095a5adc81d56ada8f25ab423f8575286620c419297052f5a5ab4a198831064a5c14a3c8d29104a575479c812529ee20b2aead4790fd60214a19952d0a3a20c441787cf2baa50cca3c96ad1a52209441883252e0a0494a7b882cabab3d44aea9750af5b20cc14597ad1cc6565478b88252e0620b2694c7eb0a3a103469456ada8665ab47d296ad286620c4a0e96192e0620b2b0cc085286654b4b568831064a5c14a3c882f218643c4ba8812529ee20b27d2c8332e0620b2a0ed433064a5c1479c812529ee20b2b56d43310620c94b568f39283a50cc41883252d5a3ce4256827d2ee63e94b0c91f9024a51e441285d7010a54b44168f2328f6560499a970c9e4751e43f58085286654b428e8825081a175c41883252e0a20b41298f231ca24c9cb2f949f1ad55076a0e882c9ad735ac76856ad906250cca3c8085105e5ab48ff8a35135e587cbc48113203a288cacf953520da51e4805883128660c94b82812528a656545418fd12bde4474419920d2546398c4178477095a300c412840d0bae2e64042882d170a094cb2f8a6d2c1a3c4c8119579285258b49d08b37233e267c90a913329be2ac40c381830b6a5cc49d98faca9bf26bcacf8f13180620bc4128c171062537c79e8ba12b864f4ca729109227645249098fcb1c82552c65956ad9ea25d4441990f10a3a54b43f596aca74350cc04283252e0a04944198e63258a099412f828b241a4a8c0898477095a4e8481393eb2bea4c54a8d8d0b00be583c9158e571fc212fc6789790ab2b20cc0a99594a8a720bc0898477095a514c418882f1ca657e44165453a86620c490692a328f220942068085105a5604a298f3f2bee527aafcd4790a3a1facafc8085286654b486190f1064a4c2cb108125104a175cb8282531ca24c9cb9f943f2f71394e4178125022650cc41883252e0a)) (q (ReplayFast.packedGroup 6 0x20aa96ed143208939867308827228620cc96e86d7104e1b748a197231c324dac4158433280a20bc776827d14da5f0c8dc90d1144610c4af58e3d2f0644d4a88901d28c228d485c966f1b622cdc7ea95131c862abc71c931f105a4c8c5428829180a267cb3885b5199a451c60b8e3f104a4b244d897c3146a2cdcb228fcb2a064d14a8c4e3f9c7e2e64b0a9133226e2e84ae194e5221e39047fe910ca5bb1f9c4184db19cc236c441992dd0fce20c296ed2dd1cc236c441987eb10521b5c36d86dd0da25c8c4138e1926d620ac2188433280a59c42da968b105e0c3c8bb8dcf26ba3a6483e82db1b9220bc18797230dba20ac2188825095259c412a86db0da2372c6de80352a0607bc6688fc1105a40bc307860500be482ca0896089b9320b40308dbd1b92540c90084e71d354d766d892dd104e386441586d70dba4dac2199405105e45dc18785b5105a4d7472e8dcb1d2e3e1c7cd95651d7539764168e61284e36c441987eb10524b744138e1910561b5c36e972326d610cca02882f22ee0c3cb3886db0da2397467691732f29397670c882b105a4d74b918db110664b7441386d70dba4dac21994051b9e10c4412968b095216d4b388e610fd620a412a93d91cba36f4841946307764d24bda4dcf905e0c3c70c882b0952209c2da8dcf1fc60b64a3a90e51ac63852bcad3af2f2a183c837517783aa20b296ece611b621b5c36e90f125ba45dc41352dd906620bc13e87e7106136c68a188269cc339848a188269cc339844158db110521b7441992dd27713986a1988269b6336c47309143104d39862188825086a10cc4168e610dae1b74b91883320964154a598e751f3643c44178831061e075483f909b19da4ff418197710566460cb098ce29b6338644154e619cc2508c4134e618dba1b5c730905520961b6c36897231b624cdc41351b9a03a28d451191b9156210c441289b1133e4b247cb533790664cdcb45936b0f9620ac2e088bd0ba21624bb48ee71b125824235947709a2133c91f4db19c3236c28dcd01d144638f4bc18a35220641326d8d723144638f4bc18a3520da36c480e86dd0dae3984a59882f20aa43c44198b370da24f644158aaf2a2210c421984351c72550c41289b11cea267c85c931f2592099c4188c172d1259bc7ea9513064a3bb4413968b237237f44148b851f0a405ca8193231c8e3e1c6728b99222e21bc5d096012a564efcb204e61a286209ab91d7231c3220aab91d7231066202c73088250862209c70c84a91fe55c8e4119143104d39864118e611066450c4134e61904639848a188269cc320b4730820f04265c8c8cd882f06225c2c9a082fa9cc33984411972f0a62202c3f594b3105e0c448258f9b2c7e43c48d391532b5a20c2b91d723104d398641385251cc2208c41696db04a6202c03c972f2e4620bc188919d2b82032c8838cb52afe5bfc219843527a1570641688232b82209c03c92c52e4620bc18894210a4a398470c88292db6094c405972f275a517c84e8cc11ab620c4bda91731b9a4dfcb3a56db80f209ac962545f904601e441682531c32209c98680d1258a42762928e611052202cb9793ad0df6099c313909d2e4620bc188919d2842517c66088312f9e5b6ca49977b1e96415c74e860d1fce1c6c9cd84e10eca3bea660c82f06223304292880b2e5e208cb7f96d922e6378ab97c8230d1a20cc8a18826a75b4eb4b97537f905e20b49bf8cff2a894eb69d696b52e46209ab5ad6b510524de4418931b10464eb441988270a4a20b46f196feae4720cc411880b28665c8ab7fc82f04fa5bfc4118253062201e4bb9820f2d8207349878e5d2d9e16d49af930caee720bc188919b25e1378e418882f04fa01e41298de2a6f34eb4419868d0fce4de2b5ad3ad10661a3440585c90a625ad4bb9882f06223ffc41193ad2d6a20bc188883310161a34a048f9b2ee643c48ce95ac9fff20c47ff8ed90e364e048d155ad80f2209c70c95ad105a094c95753ad9046450c41352b5822a020c95a4de3905e0c44418931b2dfe378c02f8cb5275a03340678d251cba3aec1b296c926b620f467d9074a13b1b84335909d0d423b9a70cc8272866208aba1c8232866209abb9c8330fd658faa11d7c3104538c67188a35203a508aabecb4b2af9567659b8aaf20da38e46d8882f1dda3014b329543263e58b49eb9137227a39048868ffd29ca4fe490a959d233e5dcc8268a23220555f659b91252af953367f68823106253346569743022a501abe1d4332f8620aa671cce31c315edebdb882523b620c44169433105620942e791431e36513c9ec941aac0f348c3bf9606ae970ee4b9852e5944638f4bc1901d146a2abc8818cc8af6f450c03c944f1059450e8a19433237220a28a1d143286620acbdb85252a4e20b28a1d143104a1bbc4169433105620bcbdb85210a46149497284312f865d2c4188f67096a40dc7ce83c51ab61e4c7d58e72af6f50cc8a1882b104a173c218941aa28720b48a19433095220aa8a1d7030dd6189c1088079228650cc41597c32f6e415cbbd93c10f26183477386690cda3a2c815880b10061b54a938fa9105e3bd4b2b93651ece48048bd94bd0902523c71a8f091eda5a843ee8d4d1aed5ede8a19433105620c478d85b52f6d35366a686a69d173a2c2199527105e3bd47b35609ac1220aa8a1c82d2e06) (ReplayFast.packedGroup 6 0x20aca11917f182e20c45578a352222577c53696652a865a7c5e18ffb10462d2c03c8f2125c64bc4746826104d64a8c18b830b06222cdc60194ff29864eac7b18829150a4f5c7b591e1226e48cc886925d1ffa375c689938aaf2720941e585cf0df25e4c80494cd29fe10a4a344ee79f1232bc77396b3195a3fdc412940707965bd4b7754c984fa5322b91d72329313d8e7b195e69d93208cbd98ec91f124bbaa4cd2dd105612a42da94992b5220a49c9952725ba20aca1184a90b6a5264ad48ffb16962abc51a8a231c7a4074bb7937d224a5e2caa18a85104641149ab91a11ea64b947e491230b8220944d895bf17864b245cc8e0b219a47cc60293d71dda57ec7fd8b852b3557ee90a93f92bf64f3c5d08b852676267cab44eed9ff62d2c96e8aaf284628d45118e3d203a5dbc41584a90b6a5264ad4937d224a5e2caa1904525ca56fc9ab9123234217044118fc91ea6209470591f3180a4b244d89393150a20c460b8eed2256267cab451f39ff62d2c96e8aaf284628d45118e3d203a5dbc41584a90b6a5264ad4937d224a5e2caa1904525ca56fc9ab9123234217044118fc91ea6209403c8e0b1732433496489b1150a267cab491f2a7274b744159423095216d4a4c95a91ff62d2c5578a35144638f480e976f26fa4494bc59543150a4e4cb388823105e300cb98974b133e0eec8818cc92b7e5edc8229357267e3d4c7e4882513624b2403c956904a6420c811917f0196305c684912aa9335edc96e882b293210a41e5842d09521be482285b522524dac663974b0efe11dcb14966d099a3ac42ff8d6ea253508c96e882b293212a445483cb0df210a4216929b225220c2a4cc8231cc2208c9ec8253293209146af86f72d1241b496e9423144640745369626a0db41b441792dd105616d4a1184a9175a2ebc705822304421af436185c128de4c5cbde506dad1230146af92dd27b2508c5cc8bc3146a288c71e901d2ede41b493a91032a6a2abcaa18def169656fc86693d72872267c4119423104a4b244d892dd203a288c5578a3514da43daa1ccc051ff62d2ca1c95331a264fe471995eb1ff6208ca9f91ed2c8957ae5d093cf2bf55a266af92dd10564f644118253284620945cc8bc3259226c451a8a231c7a4074bb7906d24ea440ca9a8aaf2a8637bcb388b4b2e625d2c68b933f22fe267c1dd9023182e5a2484195bf219a032c68495eb14da43daaf5cffb10462d2ca1c95331a264fe46f39137221a3ff478e93cf174254fc8f696449abf4b7441593d91046094ca119499048a5ecc4128b99259226c451a8a231c7a4074bb7906d24ea440ca9a8aaf2a8637bcb388b4b1abe331cb98974b1a2e267c81195eb2d122a14adf90cd2ad247ca6afd2dd1056508c6af883117322f0c51a8a23203a440c2da9671105e301413e91472c5a4f5c71993f9242a360c53696269b07508c96e8aaf146a288c71e901d2ede49d488195352a862e146c1549990464b7441593d9284620945cc92c9136228d45118e3d203a5dbc8369275220654d455795431bde59c45a594992e96267c81196892b7e43348f98a6d21ed526696e882b28461bec6af883117322f0c51a8a23220616d4b38882f180a09f48a3962d27ae38cc9fc921528464b745578a35144638f480e976f24ea440ca9a9543170a360c5369626a3e72f0c7fd8b4b287254cc68993f91bce208c5cc825317864b7441596711ff65cc4ba58d17267e45fc1dd9023182e420c0658d09226e44347fe8f1d279e2e845c291f2abd711dc9b592dd105616d425495eb293236ec6968d531d2638ba795c30f060558b65cc942325ba28d45118e3d203a5dbc83692752a6a2abcaa18def170a58b26afd2dd105659c43c98f0f1abe4b9c6a992ef1e55357e6af88329c6730144178831182e3bb47195129a5ba20ac2149423079622a421684a90df24a6c60b843117862d2c5578df314da28d45118e3d203a5dbcb32954322064134adf882f04fa3bb4b4f85b52ce230147fd9147173244a49eb9137221a3ff4a7293f9242a2e146c1512b97863fec5a594392a6644ac9eb9137221a3ff4a728d1327f137866f08d372c3938ce89b8e332219382e705956ea49b4934a194d1f9a3e581a972d2dd28464b92bdbd7b7104550ce4119433105544368869213227958de4119637106553fe41794ff10655c0eb818822a3434b748d055f1a5ba57c441955a9a5ba56a29abd2dd26ae20caa0dd2dd2835434696e90d0a49f208c92788329c63288c718510da21a390296ed43310453fe65368827284628d47fc4df394da209ca118a351be5443688692dd25155eaebd58832abd71fac41951c7a38e20ca909d2dd24255256a4a8832a4df49bc41954c9a99220ca9d5d3ab1065549e96e9526998f331c41951a1a34220cab9bd73710655f3ebe78832a437486c4195499a93220caa96d52d10655aa6b548832a67f4cfc419566dacda20caa54d4a910653cae79588329e1f3c3c4194ec99d9220ca769ced3106546e638a8832af871c3441954058e2e20ca9b5c7cf1065448e40388329963231c41957abaf565102b78c8250b9e5bc2657ccaf1962448ab13d627146a2abc881904ca5bb5d0c415882325ba4dac41695812e06209c9ec88250b9e46829b5c8232286209a96ec8232f6e209a70cd44128d236ea730ce611c324b744134e199c32))) (q (q (ReplayFast.packedGroup 5 0x398486888269cc3208c7308825105601e4a4a9499104d3986411882b105a39849378079292a5264413526f905620a493788292f564752730c82921a2209a7e4c82710463f2473093569cdb32bc7364e39995e38e2bd5ccaf2f555676657959ca92b32bca4a526f995e49ba8d0ccaf23415cde6579736aa5b32bca9656af995e5aba82cccaf20b157c665795f0a6af32bc9ab56b1995e5ac2787ccaf1e1d3b4e6578ed2a37332bc8dc57c3995e5f0aa02ccaf28094dae657936a996332bc6584db7995e235c4194fc9995e3f22822ccaf20894c7e98f8db71ec53c7678e913b24a24432657c82d104632bc8a18826995f32bcb819499104d32be1088823195e5d0c4158825104e508ca4c95810796173c9ec807f1fee49247c186fb03f220a481a96552a4e1024417924d1dea1e4c973958aa49b5d0c41585cf10624934a0d4f6397323d8a71cd2dd155e38e49278b36a93320b441194992f6e5c8c1298cc7105e3944804932500f24bc441897cf27823b24a6497b72e4652646638e51105e0c4417d52f1905e0c449785325a8465264663882f2f6e5c8c72892dd105616d42548311208a20941e585cf264a3d4c21486f9253620c413e82fa9ca3208c12992dd105604540878e512c6e5414a734cc7af6e331cbdb8ee71a2a44443c991db238e2092888cee72e465264411883122224b74992882aa223209488892dd0b6a20aa888d111195a32da888d7b722224b7441584b50c521dfcb5483b72b965e828edd7232f6e4b74415882300f2094c3c991db2f4645fc41297b3079259741224cb7996e3a32773d7b726d64b744158ee71c325c8c7c497b72f66208c129949900f234647c482131dce4b7441597b722fe305c418949910460f341e592b51ca2501c7c796489a33346437c8dbb1b8a394495a80bb1e4136ee96e882b0b9e208c6dd944108125ae4a54930c9a333e2496e949910565edc8bf88310426083c7468ee7182e592270cc8250796173c37c8e191a32486caa692691b7e444696e8d1f10553e26411972304a654147c456499046508c51a899f2c925c8c5cc949900f24b7455791112bbe29b4b3295432f02094c5e1882b2f6e3fec6a397b725ba4cfc4154d47a61a032c6a397b725ba5aa44154d479a8e413468f96df170a55f27c4c8232e46094c7c48ee725ba20acbdb917f1062526441283cb2b9247f270cce19104947f64118caf25ba20aca118cad23fa501c9ec96ef1fda5bc2773d2dd10565edc8bf883110465c8c12994990bfe19a477385f70bfe4b7441597b722fe5c8ca4c8213041e466cbc99723041e5264109919b17325edcbd98d231a4e4be42fb85ff25ba) (ReplayFast.packedGroup 3 0x26bc8c496652a865254b9d88310952267c192827d268a173c7fc8e391732305c9b58f2b2c425bbc59b9629144659c471897311a2e467c25d901d0b6a468490a8caf2d51485690a9737085252149fc952d2d6248746578d9aa43b4874b578a852ad2509c7ea931f1bce3c749d78de0a43b208c7308831138e487421d843905b647fab9dd73b21a220aab9dc82d292a173c254973b2e6e508ca4a8e6d0952209caf88f0f1b6e5e5aa11d423104d3f264168fc91046099c03c8f20a92b20b47e48823104a01e41338f20a1a34b74413533997863f267e4882b25ba209a730ce6125ba209a6dbc8231b6e4ce2730c82d1052)) (q (ReplayFast.packedGroup 2 0x50148dc883128820c94b968ed30b6a209a96ed2dd104d5ceeb9d8831104e4b74415827d064a12a4a1192dd10565884b7791f92ce2408aa11cb851732209c96e8a6d284628d47e489af23125cec4188c17064a398499c827d146a3cac80e959c9cc3208c7309339104e4b745578a6d1be6508c51a882b1f92) (q (ReplayFast.packedGroup 1 0x20ac8228cb1292a5cec417882726d616d423b8d1f0efe462a822d49525ba20acb9d882f104e41149b59058a92b4b7441594950b9e5cec41790f12f86) (ReplayFast.packedGroup 0 0x413949925ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000090a0000000a0001000000004000800084004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000090a0000000a0001000000004000800084004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000090a0000000a0001000000004000800084004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 86, 91, 107, 122, 156, 173, 175, 205, 207, 212, 215, 234] 0x4000090a0000000a0001000000004000800084004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
