import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb2d5e2ba)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1171a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeadce252)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec4e89b)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdfdb824c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12e8ac)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xde1ac33863)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd9dac248)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c53867)) (.fork (leaf 0x1a62cc49883) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x14785e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x128820)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4346)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12e25449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc78881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xee5d53a8)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1121df)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x111197) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758723e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2c45682d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2bc4f88f)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdcdb224a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10315d) (leaf 0xd45a1246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4d62234)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xecdd2254)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe0dba24c)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11f80e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xfbdf025c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023fc4087f)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb024a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x6a054)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c678cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x121892)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x101dfc260)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43b859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd7da8248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c460881)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc024e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x120810)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xfedf63ea)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3544e895)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12681c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd0d9a244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x103e003fe)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722d41c835)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x123816)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224446889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11a804)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a824)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394568a5)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150870))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c)) (leaf 0x1181d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023e440879)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12589a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac51883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c456891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x124818)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c71867)) (.fork (leaf 0x16625449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f478881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12b826)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846f8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc7d8830e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xfe5f525e)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5788f)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdd5b324a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62744d893) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x122814)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x620bc1682b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10815d) (leaf 0xd55a3246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5d64234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xeddd4254)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12789e)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc658523e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2c45688d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xfc5f13e0)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043e879) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba3344e88d)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdc5b124a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf55e3258)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc638a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xcdd94242)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda1ac32863)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744681d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd8daa248)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf15db256)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668c5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee35c5b897)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b724c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2644b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf95eb25a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x138840))) (.fork (.fork (leaf 0x103145) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1318b2)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb355f2bc)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f636c5d89b)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdfdb836e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc3d802fe)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfadee25c)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c440871)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12581a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12c828)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1288a0)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d81d) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3a473867)) (.fork (leaf 0x13625449883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11b806)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1181df)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117197) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be33c4f88f)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdcdb2362)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12d8aa)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728e3)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x20230440841)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x10615d) (leaf 0xd4da2246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x139842))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xed5d3254)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x13583a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b8a7)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe0dba372)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11f88e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfbdf03de)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2b44e88d)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdbdb035e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x72064)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe6dc6250)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x104159) (leaf 0xcd593242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1025fd260)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x20238440861)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2744a81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd85a9248)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625c49883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb956b236)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf0dda256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ba354668c5)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120890)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3545a895)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdedb624c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb155b2b4)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd159b244)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x131832)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141852))) (.fork (.fork (leaf 0x10215d) (leaf 0x123896)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x101147) (leaf 0xb4561234)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a8a4)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc578a7)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe05b9370)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4d82302)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10c16f) (leaf 0xfb5ef3dc)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x104139) (leaf 0x2023f44087d)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdb5af24a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x6704e)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181ed)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121812)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1422741081d)) (.fork (leaf 0x15e29c4782f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1308b0)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x124898)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb8569236)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e478881)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12b8a6)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2444688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2d44e895)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdd5b3364)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x122894)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x103e00260)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xee5d5254)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744c821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc6d8623e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e841) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3345688d)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdc5b1360)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe75c7250)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xce595242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x102dfe260)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x133836))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1cc32863)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd95ab248)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba56d236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x14227c4e89b)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdf5b736c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12e82c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x105145) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xea5cd252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x105603262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e627c6cf8d17053f5e7c68b809fab3e345bf4fd39f1a2df27e8cf8d16f53f3e7d18b729f9b3e3c58f4fcb9f1e2c727e4cf8f16353f1e7c78b189f8b3e6c57e4f959f2a2bb27e1cf9515d53e5e7cb8ade9f173e5c56e4eb7959e3adc7c58ac09f833adc55e4fbf933a15fa7dec99f05093eee49f84b70c993ee64af871d114d3ede03b831d019d3ed62fa8a350be53ece1598f5c9f6316242f94faf8bf215d42ed4fad8e0e22e439a4fab995232ac7d4c71f0506269a7d3cc8b1ed632327c3c6610cc619943338f630f3a1e7c4dc4f8190220c0c17c4e39819e38e406a4f8395ea2bdc7c8c4b913513e365bb8f6916f13e265ca8595172d3e165c289ef170d3e4e5d18f7117493e865b18b6113ce2ce27d2c0cb16993e8e7d18b5d169a3e647d18f9d1f1e2d747d28b0f163e2cc47d18f8f1f362d747d28b5f168a2d1c59c8b2d163a3e845864f99964627945924fa5969a2c144ed8b069f473e8c7d28f8f16423e745898f9916063e545798f931f0a3e247c68f911f063e0470a8e1315053e067c08a909f073e0c54f4f919f222aa27c6cf8d156d3e267c48ac69f0b3e1456b4f939f262b927d2cf8f1f3a3e6c7ca8f97166a2cdc5918b25163e2c3c5888b0515fe2bb456f8fa51f163e1c55f8ac115762abc75c8aac9f4b2b3c0668ac89f473e3c7ce8f9b16922d2c59c8f9f16622c7c5888fa195fa2bd44ea8af69f3f2ce459189e116493ade75b8aab1eca2ab275bcf87155d3e3e58a8f6f162d3e767cd8f9916013e6e7cd8f9d1f1e3e2c7c38ad115a62b2c55f8ac115762abc75b8aac9f3b3e5c5704f9b9f2a2bba7cccf991f2e3e4c5714f999f2a2bc27cbcad91eda2b6a7cacae71ece2ba27c9cf851f1e2b527c2cf891f0a2b127c4cf8d1f122ad27c6cf911f1a2a9a7c8cf911f26384c7088a809f273e045474f919f062a727c7cf851f162b0a7c2cf891f0a2aca7c4cf8d1f122a927c6cf8d1f1e38447078a7e9f1f3e045464f8d9f062a6a7c5cf851f0e2ac27c2cf891f0a2a8a7c4cf891f16383c7068a7c9f173e045454f899f062a627c3cf8515423e1c7c48e0b1c1229e27c4cf81150d3e1e7c18a949f0b3e147c38e0d1c1629ea7c3cf8115113e1654b8f83933e2a4a7c0c99b15093dfe0048a2900153df60048a2700153dee0048a2500153de60048a2300153dde0048a1b00153dd60048a0b00153dce00289c9000d3dc600289c7000d3dbe00289c5000d3db600289c3000d3dae00089c100053da600089bf00053d9e00089bd00053d9600089bb00053d8e4d0899d13693d864cf899b13653d7e4ce89a113613d764cd899f135d3d6e005899900113d66005899700113d5e005899500113d56005899300113d4e005899100113d464c6800a9e9f26240054f4d930e002a7a5c98500153d264ba800a9e8f25cc0054f4592e2002a7a1c8fb00153d0647c800a9e7f23dc0054f3d90b2002a79dc85700153ce642a800a9e6f1ccc0034f358e62001a799c72f000d3cc639680069e5f1cac0034f2d8e52001a795c727000d3ca639280069e4f1c8c0034f258e42001a791c6fb00053c8637c80029e3f1bdc0014f1d8dea000a78dc6f300053c66377800a9e2f1bb40054f158dd6002a789c5a9000d3c462d380069e1f16940034f0d8b46001a785c5a1000d3c262cf80069e0f16740034f058b36001a781c599000d3c062cb80069dff15940014efd8ac6000a77dc56100053be62af80029def15740014ef58ab6000a779c4e7000d3bc627280069ddf138c0034eed89c2001a775c4df000d3ba626e80069dcf136c0034ee589b2001a771c4d7000d3b8626a80069dbf12840014edd893e000a76dc49d00053b6624d80029daf12640014ed5892e000a769c49500053b4624980029d9f12440014ecd891a001a765c48b000d3b2624480069d8f121c0034ec5890a001a761c483000d3b0624080069d7f11fc0034ebd88a6000a75dc45100053ae622780029d6f11340014eb5800e112c0024eb3800e11240024eb1800e111c0024eaf800e11140024ead800e110c0024eab800e11040024ea9800610fc0004ea7800610f40004ea5800610ec0004ea3800610e40004ea1800610dc0004e9f800610d40004e9d801210cc0054e9b801210c40054e99801210bc0054e97801210b40054e95801210ac0054e93884e0022748c42500113a3e21080089d1b106c0044e8b88320022744c41700113a1e1e680089d0b0f2c0044e8387920022740c325001139fe19180089cfb0a440024e7b851e001273cc28d000939de14580049ceb0a240024e7384ee0002738c275000139be13980009cdb05140024e6b82860012734c1410009399e09f80049ccb04f40024e6382760012730c1390009397e09b80049cbb040c0004e5b8202000272cc0ff0001395e07e80009cab021c0024e53810a0012728c0830009393e04080049c9b01fc0024e4b80fa0012724c07b0009391e02c80009c8b015c0004e4380aa0002720c051000938fe02780049c7b01340024e3b8096001271cc049000938de02380049c6b00a40004e33804e0002718c025000138be0028023000d38b60028021000d38ae002801f000d38a6002801d000d389e002801b000d38960028019000d388e00080170005388600080150005387e00080130005387600080110005386e000800f00053866000800d0005) (ReplayFast.packedGroup 6 0x31fa8d6ccb71ee632e28d5d1ab052e33128d5c9a70e7a33128d4cd63064235828d3d1a7135636dc46e8db4a34f36d41d28db6a1f743ec6eb915f1ba943ee87d89ac9f8b37dc7be8df8a34b37fc7bf8e009f9b3f2c5998fcd23323e745874fcb9f9646947c18fc4a34b466458651a39762468c5d885b71765468e4d181591765468610189a4a33f26942c986d90cb5467661a8223186d466e4d69061208624828cccb0500f22c1a8cbcb6116c615542a78f62a32b119c4cd8034a32726942c986d9208946463a0882708b61d728c7cf6f1ec146364d687ad2299462e22f85dca31316242f851878e0a1d928c2c82f105226e28c1d15f12060f8a8c0c6650cc640828bdc78922f545fe46488b0a2fb36841c18da2a2f71e347b151798f6612b4251517789663d9c3d984bb211945d62f78f031d9a3d8a8b9c9a922de29bc3ec51719356220c52f8884a2df1f444d4516d834a26da781c5eb1e0617ba8b5c6e70b1a17aa8b4c9a5225201bc7b051679a6634d440489a8a2cb068c0b35163935a248453789289f670abc7d95161841a26928afc3f122bb454c4d5515b87be26b28acc2cf1cea0b528abc5d9134545567808f090bd9454e49e83f3135945462a18f62a29f06b40d78f5ca29b24e442e892aa2971b1c12589a2a29326dc12d82110411451e17e82ff0a5145164d1814d2287268c08a819102dd4506109811503e144fe0d7805aa27b269c3b888a30bd944ee1be837f1ec144e61a283431eb944de1ce83a7136d44d63cd87a11ec544ce4d4870b10421eb449c912ca26326a43eb8a5f0fb144be1188a090d6944b63e989a8a25721fc4d55129840608247319127842a3d82892c8f10bd5448e4d6901907b60b3c1a38fa911e2229a890c5510aa626e288fc8bb116e22d445c8f630a9644762a689b8a237368445e8da2a233403c1689117900a202c7b15115900a20044058f63222718244dc511183d6274c0f7510f942a0e62886c9ab06fe045c1a9510b9076210c4dc5109808a11f44d35077880e41da883c5570ab226e2882c4ad0a45440e30b8615137144067308f60a0871f0482150ff8e7e3d7a87ecddd0826377a879c6c321e543ee6ea8dd7128226a287cc6710cd626e287bc6db0c621aba87ac6c30d5543ce2d784ef0dbe4192878c675137143be389909121db22fc46189b8a1d7416c49050e9a0421d7a873cbeb1801439661a8219186d438e2d6902ca1c3211440e50df8982196286ec591219d436e2d786b2a1b31f6c4d450d78e3a23c482650d5934a1b9c263863720d13bbe7778eeb0a41434e1c489b6a1a326944b0858b0ca6196c2638f13219f2584811905d9156298c457508fa11e268a77ecefd20b943362d990cb8ae2159a864c52f0a721492863cdc51ef2371a827cee7209d431638d88a6a18736846d188c911963d8a860cf63217f1c143ed50bd92aa257482a5053a0a6269285dc9d701a542e649790b7924a296449550538b26414a85acd111a3d42ce6b68f771add42966f090a4a1631c2c4d550af84c6034a856c33b07b542ae32e89a4a1531c4c7b150a7a0421d8a839d0731bd542968398de8a14722dc45a89b8a14316b42c79030a13f25644a889b8a13b0f8c50083da9e633cc479a875aa1371b0c2778524a133198c32e509792fe2564372898ea12b268c2ec8f090bad424e3898f31212322a453b88aca11f3c3c78585d4a0d341a44d2508d89d6128a845c5771ec542260d883dea10f0cbc4d550858c46159a833c96920cd420e4d185f90ad21772840c5af0da241fe2fd85f2a0fb17ec2ff89b8a0f736841c08da2a0f31dec51a8778a0ef06c41f250758eba299c3ad50739bca3dec6f350718b26229a837c6e720d141b631d86391ebd41ae8118920a0d32584833c5930ca5416e3de905aa0cb1ab452c86b2a0c71e0c46a875ea0c318dc31a8f5ea0bf1b0c2778522a0bb3bd42eb505b8f763d7a82cc5eb149a17b282bc637204541563c087831371414e4d2896111e2194c31b863520463d7c38c88a6a0a3268c2eb8a4d0ba93cbe77890211ec63cbc3ad504f9e6e3d8a826c9a70ee6299c3b850398d8640e2825c70b127221fa808d011135141268118fb8a08f17042e78fb4a08b269431889610ca5410e3df8f5ea08318c44d6503f823e15f44d5503d865e0cd47dc89aca0771cdc37f875ca073209c27d8522a06f0edc1dc85eaa06b268c23185fd0bb940ce4d289630ca540c67b4862b0ade159a817c93f124540b62c785eaa04f409c378502b8b5a4032814cf7f12fa23b44ac898ea04f19f433d9020a04b1dd45318778a04721a44358f5ea0431e143bf8f62a03f257c4d6501d88c61e143b0501b86560f9280cc33b080a0f6a80bc40912da2692807c7f5201d4056411881f1371404e15d82bd1eb940467f987d7201f1fe47b1500d8b1e21ac2b3500b8bea29242f75009865e0d1c4d5894d1ff9401e06e80df1ec140164d2840700ea080a801ca050c9940064a7893f07c13ffe20383da9ffb1c2445c88809ff71e943d48f5e9ff30f6c7fbc2b9056e3d727fac777134d3fce4d487d31e5e1f5a7f8ce071c2d3e9e7d38c969fdf3e9c64a4fed9f4e324a7f5cfa719213fa67d38c8e9f273e4c5d74fe79f262eb27f2cf9317553f8e7c98ba89fc33e4c5d34f899f122e827efcf89173d3f767c48b9c9fb73e245cd4fd99f12)) (q (ReplayFast.packedGroup 6 0x2ed28d3cb4f1f8b2c9c59d4fc795763f1a8d2cab91f8d3fc67f891a51f8a37f28d2d1a51c093fc67f891a71f8a37ea8d3d1a51c05431e8638dc3234e36ea863d0c71b953f067e08dc1234e36e27e0d0c71b913e2e7c591a91ad53e2e8598d769f873f0c8d48d689f8742cc6ba4f839f0646a46b24f83a16635c27e9cfd31f063eac65a4f83a35a330a7e9d1ab199d3f6e7ed8fd31f5632ca7e9d1ad19813f6e8d58ccc9fbb3f747ed8fab19613f6e8d68cbe9fbb46ac6654fe59fca3f747d58cae9fbb46b465e4fe5a35633227d3cfa71fca472463d4fe5a35e32227f7cfef1fca472463c4fe5a35e321a7f6cfed1fca472463b4fe5a35e32127f5cfeb1fca472463a4fe5a35e320a7f1cfe31fca3f545c68fdc9fc7468c5dc5199a3323f8c7ed8fd3171546668d18bb69f8f3f1c8cc8f831f863e2c7e091b0a55f0cd443189aaa55b36f48dd8dbea557219c2b9862b24514aa64d390211ec61d8c7928ff4a54f1fdc3f99113201d44564049114a04f3dd435b90269f1f0fbc1fc8f8ea25344a44d24ff9935a100c7fc513f9ece01c489f52a59ed2056c0958104a54708dc08d81eea38734cc69a9167238545fe389917ea5433dac3a187190df9476e4d4893923b54a7e4d484b30ffe1f5a94ecf670952128a8c4c5f923114a6e15a83171f9d4a667b3806100b54a5e18d880d05f14a567b4832d021e04128c5c9a30bfa462a949cf67011601c402d5291807e01048849125134d45e67b39178a51f3d9c2759178a51b02840df825f02c208c2865cf6921954a2e7b3807500b5447e7b3913ea29b45344d65121916a22dc890911ea5133ddc3ff885aa20b13cc88250d7a1ae269a846cf67211940f6194903ca12f3dfc84b4faf9f5e268a943c9a506da0dcc1014fad9ee63eb2806cf69201940ae7b4902aa03340644d6528585aa283c16b528385b227641694e7b8a4a28e42954e77935639dc73d8350a503268c0b589eb02d949fe25a8f6f0cfe201c274527d87c226b277ecefd134542ee85d80d6a14321ac8505079a0f2269a93dcf6f011149e61f089aca4ef0f6c4d6527587c626b2939c65b134949c632b89a4a4df19644d2526d8caa2692935cf750de149a62ee89a2a4cf3dac37e52659ef223f2931c88113553dee7bd8976a4c33dcc39a525f8ee2269a7becf7d084549763ec89a8a4b71f544d45029908640a292cc595133e04ca92bc0791342133292ac0791342133a929c7d7135149467b6848ea49f3ddc42d5025a04a269a926c77b134d492e3b989a6a4931dd44d35247869e26aa922cf690209490e7bb8326a4833dc42d5523f9ece016a91ec355135548ee1a889aaa4730d4c4d552379ee2051a91ac171134548ce0b589a2a4633db4029522f82ce268a916c16d134548ae0b789a2a4533da42b35227840e2692912c2091349488e10289a4a4433dd4138521f8416269290ec8851355486e2ed89a2a433175c4d15217910e26aa90acf7d1315484e49289aca42324a44d6520f9efe263a906c9211359482e43e89aaa41324ac4d65207924e26b2902c92313593e661ee89ac9f2b3d9c25151b59efe10a2718ce311c6e46528a9c9ab11b6454c89551e5806611a44d14fd59faa47945b58fa116c22d8c5b68549169a2d4459e91b5164613f459251e5a3ca3e545a68f9923ca48148da8b3f164e3f1c8cc8f831f863e2c8d88fc11572273455d4f9996722cf47cc91b4a40b2c8c0488b24a40706ac900c25f046147fe3558a510d5d47f60b489a2a3f726b44b0863122c547e604f809b1eb947de35f84b70a4d47d6232909aa3e709a401f80cea3e32f943008be6a097412c4d551ef86663d728f6cf650e7611e422a51eb8bf23ec28f4c7ff100e26e28d8d1b115993e567ca8b54a1f743ec6ed51e7a1f637628f2cf9516ad3e0e7c18af8a333466458451e382a2055c7d951e1934a01dc13491a0a3bf26a438588330fa547760f689f103e1476e4d4830323b31c2c3ed51d799ea0a9467b51d5986a19a461b51d39a661fec69a51d1986a19bc61b51cf88ce1d8a8e6ce391ec1472e30781a31ec63dcc7b051c998e21b8c63751c79886311461a8c371852281c61051c599ea1e1c67b51c3900226e28e0c07900ea46fe32989a4a37b1b7c35451bb878223cc4d34fa5876e3e928c3d021230e3d8a8dcc0a1046146de09786d913493ade49b893113713f3e50882f89f4b284c1cc4f9f8fee1fcc4dc4f8f924e1e9c4d44f9d88ba1d727cdc1cb03923d7284ed09d13593e8e2c985ea9f97268c81f824702d13f363fd89a89ce73d9422a503f823a40fc4d14e5d9cba39cc7ae4f8d934a162c3318656a0df41bc4d24f898f5e1eac7af4f9381a6276406c4f8599ea0ab467b51b3a3663e147c98f891fae2e4c7c68fcd1f963e8c7cd8f9d1f1e2dcc5b08b7516463e7c7d28b2516c6143457b4fa595fa2c447d28b2316c203245824fa5963e2c3458e8b33168a3e945ac4fcb9f962cb47e78fa116813f367e78fa11f9a2d145ad8fa316e93e168d18bbca3672f445e791b3177e3e145e051b39fae2e3c7ef8fe71f2f468c5dd4fd79fae3e5c7ca8b5b23663f345a34f9796e23e545aa8b4d16de2d8c4f48b609f2b46cc5a18b411f3e46d67e48b28a3673f247e58b2e9f933f248d991b51f2a3e5c8d88eb6a36b3e0c57d51b3a3322c2a8d8cac922122b2a8d7cc7d1eea) (ReplayFast.packedGroup 6 0x3b9c7709252a8133bcc7759252a80f046c91c5405a4de3c148df5403a1b23bb489654018dfe499a9ffc1bf03823d729fec1b5036e3d729fdc06b24f54fe69f989a3074626ac38588dd27654fde4d3924914c23fd29fac47124914fce23188e327854fc65f2860717cd4fbe6aa93211aad4fb664c870d19354f2e1bd93caa7d715a491453d39d8617ca96bd2d726224b646a692db1f864f4a9f4c079059d4f7633093dca7cf3d8c8c3870527cb28bc3b150bf900a42fa9c5c9a50cc64e2a9f1d2291ebd4f867b1900f0e221fc29efc263019d4f7633389b8a7b734ac69e53d980ba48fa9ebce85136d4f564d390211ec61c44926501d91b640729e9d2df1b024f349e8cd8d279f36646d253cda3523f0483991e71fce42947ea53cb86f226da9e4c6651ec54f1e13289b6a78b304c61453c38ebe296c3b053c1895e3e529dfc47b21ad4ef633284c524dd4eee2558f94a77344ac7869216a76f115c73953b5934a161c33192729e273c4c7839272a7671d747648764a18326a4808900f096a43029d8c4610a8614a29d7d00f1ec61c1492e53ad82aa4eae1d1910ea75326a4385894d22594e9e23288db0eb94e964188465096e1b2c291515393561c2c2bd9152a7471b0c9c4515d87f245729d0c9a5081e04c48f0539f8142097c067539d8f261e3c4dc539b93564cf49a85349a69226929ccc9a9129a477a9cbc6bd21b54e5693b9393880e26929c8c093012a3d72913d22713e648929c7cf5f26de39ca9c6c1c7038a4c7a9c5c58b24e54e262d786b49e8b3d144dc5387934648cc4f69234a70b18ec9b2936120d94e0e0b081631f654e064d6840721394c6e810867126354dfe2de81550d514df649c89ad22be06c48ad537b8d52293c3575379837a06ec98f53778982150429f537591e23e8a9b9c45b1ce5452e8a582370d5d4dc64d28213024e487a9b7c5bb0b723d7a9b6c1511eb94dae47585ff0bdd4da612e8230a6cf497c9248f2722e94d962da85b31ebd4d8e80585ff0bf6427a9b0c45d1ce54d7e086812d24894ca6159809326514d76086814924894d6e4d484af129a4d5a9acc9ab129a1c2c93150cb8b66432a9abc9a90e164c3a9aac4b30a82149a84cc9a50b1642629a9cf6320421c4c92653519356485c90e87070af23d8a9a7c85f10c23d7a9a6c70124cd4d2e0ae814d13461af42db86b2a69313049a3c665268b42ac525926ea66f217c99b5343880e104c90653418472025c0d58230a67f3d748a792a4a67b22e445d8f62a67712ec94e533982ba05344d185b721e9458638092a0a43f269490f89dd22c14cde38192a0a3df0cc48f74e5b9cb6396493b5335935a101c93b9333838e07147ae5331847a0944357532f82564912996d22f13ea47f2995c191032a3d82994c07500c2447a993c24b046e43da992c9a3048e04348fe532389fe3e52990c83313514c7e14d829d1eb94c7643288671ebd4c6e82a866b20414c6643293178e2e499a98acf1d1e42229a989cf231e3e229a988cd3f1a4e344c68b530f93522084896530d8b5e1af4358530b8b76142c35453098442079a7c1cd7d1ab23e0a983cd371a8d4c1668a8d28a6073454692530199f2342a8d5d1ab19cd4bfe6698ce6a35b334c67551afa35e46b297ecc3b189d4bee61d8c54a56346c461252b9981e30927f5cc0f18553f467e88c00a347468c5ee4fe9978a2f727f2d1a317ad4ade5e28bd6a35746ac95b8fe51fd232828d5d1ab19a94ade95b8feb2572319a95bd2b5256e314295ad2b3256a30f2959d1b12566309a8d8d1b1256230428d8cfd12362300a8a4ca0107da26941f491489fa33f647e88bec9fb3468c7ec8bd8a3473f848d18bc6a5f30c8442751cb8c0e066c8e552f78b761b7c28186a8a10b16e44308f690b1e15cc84250dd9d4a3a8486e50cd9ed2219c31c90cca5eb1ba42c052f38dd2134a978c96f09a14bbe1378134a5db0f1401d52eb882a09fa974c41f05d54b9e20f8226a1f7107c0d44fc5883e03ea8d3c41d060d3f2620e80369faf3f5c7e451999fae2d448cc91a716d13f867eb8fe11f8a2d4a863d0c721f546a68d490faa5cb367c6d552e39b3a36aa970cd9f1b514b7e6ce8da8a5bb360c6c952db9b06364296ccd511f154b5e6988d42a5ab34bc6a152d39a623502968cd2f1a814b3e6888d20a59b33c468152cb99e6340a964ccf31a094b1e7e98cde9f4f316c7d352c598ba3e9a961cc33188d4b066188c46a57f30cc62452bd9812306a8d9d1b317f14aee8d98bf69f932d447f04fd79fae3f245954fd7964e2cfa7f8cdef1fe13f566f68ff09fbf37bc6f94fe79bda37ca8e4d1c917c13e5e8e48bdea36747248d98be29fc73f8c5e451c9a3923e5c7f38fdf1faa3f5c5c851c99fc62f327d5cfe317953fc66f88ff0a0e7378c83950fb9ba643ea8f3cdd123cd431e6d990c6a35336c48634fc19b5e3f027c5cd5f1f153f0e6ae8fc2a167356c85991a91acd42ce8598d729fa7329c7e94fdb994a3f6a7eecca31fb946b664f8fe4a3573fa48d591ad193a3eac65651ada35a32ea8d5d1ab198d3e9e6368fa69fdf31ac7f74fed98d23fb28d7cc651fd53fa695c8fe9235e318c8e48c72a35f46bc64052b9989a4ade61c92b598464ace60692b197fe46c65f48fd197aa3f668d18bc29fc32d9c8cc51a3a34e468c7f08fd917122d947e851a3a346))) (q (q (ReplayFast.packedGroup 6 0x401c9fd51278426449aaabc58911e217b452885f0aaab17e42c385f2aaa726b420281b124f9419e83389a4a06726942648637206555463dc84c91f29474661a8c3723a219e44dc554f93063d7c83685090d5150fe1cf943ea38f31148e38c1f1851553642e954ba67a22baaa4c4790b62551e22c8e72aa8b4664a068f62aa8716c48f65541904e1194292553f813254e2869cda11b4645f4869553d934608f4919553b833a06844db553980e648faa81c38b1ec22324a815537a99e3632a9ac9a302a25422a99c6c111ae4852a98c4b31ec554be28585091ebd54b67c8930eaa57033c4ef80d0aa53165492255278c6254964b1892caa473ea4941552185aa2834169551f821e04449315101a45638fc88050f5a6ca43d2a89cea31d3e544aa8ec8b1149222aaa8dc07705a954660a889a30d8647faa88c9ab12722174a8855178d8604344d1540b9352502c94e55158d7e12dc291550993460ea4a8455138d7a4d9435552e9a5d20ba2a88d263148a485aa87c63112c224b2a86c80b267a542e7b682e11ec1542601891fcaa0f01e403b9192aa0b044c0f455039eda3d8aa80c07923253c1678285f0a9ff0efc4d354f990ca53e2a7ec24703d153ee0899246a9f31cfc9a654f18dc61b64a7889a4a9ef1b8c13494a526f553d64788fb8a9e71cfc93354f180ee4682985d30b263940e62329038a9df1b6498554ed9c8238f491654eb8db24c32a71d4e31c7245647b054e9934e471467d54e78eca4ecc7998f62a9cb258490654e381ba01b406a543b8dae50eaa70c9ad03863ffaa6fcbe517ce066c0d18f60a9bb01dc16751518a824542733d1fd1cce48caa6dc0e101c626daa6cc109024a4912835c9ad12c241aaa20c3ef2881535e28185b508ee4d82a6acf711ec54ad605084fd0d654b5e41688371371518e4d4893f28c550e64d388eb0f064fdaa2fc9a928be496a956c4fb130647fa9e6d3cd255a50e29e6c9ab255a366c9729497279951fe27786b2a7df4ab49f7947f1a02343c67d92d69f574ab49e652d9a7de4b627c1d47f27de3e0a859d3ef216546968d28faaa35f4fb48d74fdda7da3f727e3d1a51f8e4ad462a4fdba7da3f6a963d3ed258d3e5e8d28f969fc746947f151a39f8e46948d151c9a34a47228d5cfc7234a4fb48d552b1a34a3f1c95852b3a34a3f1c9594fe59f8e46947f254d39f8e469495a8c4e9fa346947e38fd09fb346947e38fd89fc346947e38fe09faf46947e38fd6a36346947e391b118554af695d92bca3534ab48d450c7a55a431a7e0d2ad1f814b76a3f92dca5b751fc96d4fc3a7de3f0a7c5d3ef1aa63e2aa68d47f1afd533ea3f8d80a99b13cc27b8f5ea99720dc90a54c98e1a26a2a63c40b07660c6413691b4a98b04bc92254c39eba3ecc14082ce9c7f47f471f922aa98326a47af94b50dfe44b2a5fc16102c63d72a56d0e51885462e4d1918b08be17f4a5654bd9ec64cf438988ac9d7b18b431786d90b264c547af936f1d7a3e8aa5dc9a3047a05548fe54b98e325002a5bd25b14b6494aa5ac7b10f663d7aa59c961288f24e4a2354b1811e0352a57c9a324d252b65229156a8c32094a3054ab934e11ec478925ea95330d41108c36a94f0b7417189b6a94b18c44d25089935a101c84454a3934a25842c99272a9432d8c2a48b60a93f269420781312445527699e885d20b9526e31890f70db6293c354549990ba4cf490e5497a2363692a4ac7091ec5524e3659218a9233f1c8d28fd923e2439aa47c841103952363868f912259522e032912ca913018c10a81f0a90f046c01883ad02e5521635686b10a0641b28d9d1d719d2334466b547ba4da294c8df4fa18db618bc7d054838e6e1cec7af52bba34a4aeca418bd3290251ec8d954839f2e46caa40d42f177d51fe6bc92af1af546965c2903f170d3f1e7e3846723494fb69f689a8a8fb37d47f8547b9fc647229d7d3af135151e68f88bc0a8ef268c01583a328eb046c8fe54738b0e181c2f95471935212d4a37c80b22dd51b64d38ff51e064082a29d453115d3b467688eb91ebd51ae28085051ebd4ef69de89a4a8d3258c20882d8a8cf28dc29254658a8a151c4dc546393521c34a30c4b72259517e51c90d89e5b3ccc796925aa8bb1d8c3b2846728b247f2846c4c72119516e38e88b2a8b32374a2b50519346236c2bd9050a8af0e944d554559e0a17b29ecc06927b1514e79588a6a8a30ff41f383e4a89f1c4c7d6544d9cd63d82a25c5f90b0e3ed29f3d02127cd4b5e6868d1d1a564b5aa24d0211ec61c1c3b25445a88a2692a23c85d242551164b0938aa7cb4f943b253f38f0a4fcaa21c2a71ec1510620283e49f5f268c2fc85751f5e28bc934543f873626daa1ec5f91ec550ee2fd85eea873366c97293cd286f36946d3907b1b2a365a8cccc350ce630da86fc9a52042460486f4fa1898e46fa7ebcfd71f424662a1ad021278550ce66b8ce8a8632f943098be6a85f2f940cc8be6a85b34cc1738d34a85700bc9c352a7a54e493c4dc54298b1222bc78885f2a84f36246cb542580ee033aa11c9a90e1a266c13d53d39f46164c9e9542197ca183c5f3541f9816304aa0ec9a50b0e17cc78790aaa83726942c392731e1e17caa0ccee51ec5505e08d81e8a82b0fbc1f25413862e504606b9159200d503ea0590aaa81b30d433b8c36a22f34cc88b8d34a817) (ReplayFast.packedGroup 6 0x5a02a6ec40f29b95a0627c9372acff1afc8ff567d8c4e47fab3dd1c9187e314ab3cce411c760342b3bc2e725095186a3089a8abeb043c9234fef8c0e17b27f6c9a9096e59c294ac12f252947268e48fec9f4f47249618c2f1f4e310c9638c57259a3fbc85a94d125a233b47c18cff25be343cafa8faaa35f47248d75675a3923fba962d1c9258959ce8e48fa6a35747248d55671935224fc896566f89e2209c40e54d5a9aa3d82b36c08d01ca035272fc2d505a60c847d4924c9cc3398472f922aa79b36549f68d99279a4b946c48fab1b0e446c6d24f098b0648a478485f6acd700bc0d1953cacd301dcab356678b1a4aaaa3ed1c918324b0c6168fa7283e51f2b32ce631ec14da611b9368acc711944d1566190621194291565f935a24fc3d39212a05f26b43d6902eacbb26b44c187b72419596e0de82b900e64a62b2cd1d31a45507e62191c723aa507ab2bc9ad0c6225fc4ae9206acab40848c384632785594e77687cb0f92539ab28c3ef08060ac40dc83e4ac9f11d4b09559788e6565ab26c5890c0617caa0ec9a5283a28f4a0d564b97ca18645f34f0388f61b7c781564999ea1e5467b5647a1ca30fab22c3ed1ef9590e3e687cb225559064538a73115158fe30d86d929d6290c9cb521b86be3652a21cda11b46232cb0a4f8599ea33dc7c29442a4d349a4517921aac7b3abc75993aeac771ae436289b8ac7311cc2fe85eeaa6354c44d456379ee63d8ab1ac9a504be40469128e63234154c6a989010ac0718c4b0153fb80c64feaaf0c9a90fea5782b19c25f234158c67508ea50b5a15c42c69610ac5f260ca87562d842e08444db562b80d6561ab14c4bf2539589e83686a8a26b33d489a8cf6ac4b15d433185f92481588e2c89228ac4352545159354ac3f01dc18b82ceac3b1534944561b8a96154486151c998c2575c62f52dda5ba4724b0c8bdaa39347245f9561997ca2f9c4fe8bd2ac2f342415a8d06ac2b3684a818da2ac2713dc9b95611a63a4f8ab07c9ab0af61c2c905d20b14e644aab06c23701420554901560b9d963d8ab04c1ad067e5312b03c9ff03cd58164d191e5048e48d2b01c6d90b7a1aa2b00c9ab24c6297490e55ff89fe140c7af55fd832e064c4db55fb895a3e52afcc15d046157de18b8e38abeb346caf9cda52be334ac6cc8d3d2b4a54daaf7cbc11fd2268c5f78bf1285e57b65e992b6abd7259c90755e98dfe3e2493355e7934a2584310938b279249caaefc47b2bbd4da60d59368abcb560caf1cd391a76474c6919302abc31c24a2f53a78e024e9aaefc6e71f45525625985410a5152664d58939267a5264a8885772929577661a821f186d4afe4d683ef24f14b0e96192bf186a30dc6168c21140e307a7e9c8210f5a2072774c5251dd2148a7eec239299f06e41184f459ea23d12aa9d15d1272554a8e6cfb3062e45648e6512fa25e1aaa96cd2d9299d3e2e7c594cea5b73e2c96d4fed9fda3f727cbcf9717e54b768e48bf4a99f533c96e53eda99e363a859d0b31a6e352a7edcfdb27da3f4c67055db9fb63372a68cfdb19b542ce85994d09f87353c7e155a181465682aecc9a9222e183430491c2abaf092c36689a2a6a74d4c4d3559d9d5a5672ab1cea52ac552ce1a28333296626aaa4cd4991355575611c809702ba4da2ad9c8312b6556563d39594a9ef098ca7b551982c25462a3fc6df28fd521e1239486a9731cdca5c5447a88e26b2ae9d4b31359574637f89a8a72b189c4d686290c364e5298cc7bb26314c8e31284af26454d7e0a4935eab9f26b449c885d1245458642f91609ffb3ff44d554f98f7e53e2aa1c45d2a85540e1c69502a96f52dc4d455cd8c3e129c25e8f94ab97070405182b325153e867d089a4ab93189425d84a726454cde3d59336a2bf457c484915a9fd346947f455c780d60352aa8c61f2aa151eea3d89a4ab8b257c90455c381ae278c06855c1927e481aadfc33d067e3d72adecec51ec556ee4d691391f3156ce25b95b2ab734084adbc4610ec556d649c89acab671c2c4a687dcab634c7490955af83ce56b608d89a2ab5713ec36c8631274556a64d687a712be511aad3cf651ebd56966a68fc2ab4711ec2f5559dab3a26aaad0c0a51eb9567e3d389acab3b4cf42bc9262ab3715cc9145599a8a63d8aacbc5fd0be1565649f95258c425492ac9c33706723d72aa8c4af2aa15646051923eab1f026404e8f5cab1b1c2c9d3558b81aa273c06b4f83a5b24b6aabad5751f0626daac4cfd91fa2439ca178bd2ab0f03544e880d8ab0b34e4ac1d4d11a9242caac0d57d0d51489e91389a4aaff149c5158528a87b17f4a1e557d8c5e18b47af53fb9c5a38ac712912727f555ee5b180e916c155e68a8853ea92f525c7e05577928e48527c1ccf51f0633daabaccf719ea0aa4ab9d1c5134d55c667a8a1719ed3e0e3c382ab134d4c1e9838f82aadf16bc36c86b0a1ff1d0487f5279935a3e6450c9278aadb1b3c35d86aeaad71aa452086b0aad349bc5239270aacf097c06a5565829e054c7ae55639ff64f02ab0c2970e7a269a727c1e91c9e07baaafc9a5183e4754aaecc29187d524e4d184652925556e051931ea8fb4b1c62b92cd1fde42d47ed92d119b64b6467692db19fe4b7c68791a91a3641cc695947d1a7a42946a691e71f864f467e094cf27a15566017819502e5518649f9460a7f7)) (q (ReplayFast.packedGroup 6 0x315cb3a94d1185230fc9658ced18a633fc8e4971919ae4b3c67493eeade73054b7957e19ee6465ab79cc1f2abe30a4b7952efa5de0f1abefcc5323915f7602f923eafb701dcb1a57d981e626dabebc07723e55f561fb89b6a1fb1afc87e57d387fa0fa48ad564584925912acccf91225950a6a149598afa3026c03980ceaf9f4b7ca9b93cfa79e3eaabb8c23703725dc2be6c38b071a3d82be5cfa9059d5d1e8109746af9311843af57c7935a564c95f57c5934e403c9ea8f63204229843829260af871b64a2557c18e1624e4a0157bf9b4222f46d157bd8dc61b64a7889a513fe01dc91157bb88e617babdccd191a4e344caf15233848a48caacdc5912b355ede036958a9ce757fc7af84771ce55ed62c588cb11515ece85d97ad2a555ec603b952aaf5f1b8c35457ad9d26536abd5c08d0472480aa7dc9ab07de53eabd4c94b128a26e2bd3d3611ebd5e9699d8f5eaf47475c66856ffadfe26aabd0c3011ef95e7e18089b6a81f1994a07579da5fe4c02792cf291e4a4362bcdd0ed10064982bccc7f9296d5e5e3848888a2175d044d55015a02a442abc3c7152f0d483e370920eaf2b18c4ab7508da0c24232bc9c95124115e460899244ac6758cc4d2539d99ea4e7467b578f88be150c73d578d83721aaabc5c6352f131634914523da47a26aabc3c8c911513ffe1588ffeaf0b5a3cb3f5783a2a239eabc0c70b22dd5dd63179774aeff01e49e0577da9b63e4abafca4b2ebd5d865e99760aef73b142935779a2b244a2bbbcf9b24ed5dd626495faaee7031c06291fcaee3098c8dc576fabae08dc35957619fca5d82bb6d00f096644c2bb5c4791ce54c5e3819316ae2312dcb885769909a20fc851575d81565d72bb3d42d1ec25d9669982e11a695d8e0dd974ca833506c8cf9453283246fabb0d0e728f25a7abafceaf1d665d3abaec0a923f9442e885881caa1734cc69a942d2a16445abadcead1d625d3abacc4ad21195b9609196e4aeaf1c2c89656c393561c24b6152678e061c6493357558c0e555aba9d7052bc35784a98546f896651ba795cf2b2e553c16303860f1ec53c3e7878f04ac130434b045751986a5b6c61b574fa67a22c482e87130b163d8aba6c10d24895d2e158909cae93162c82e5747a78611848c35745862e5092a39d4732aaa48aaba1c129246d5d0608d947ca8ab3c3ca2a573f9fe650247b1573d90625302abfd57f0a52119c8fe570fae1e3d8a8d5d1ab26015cee69982df1a695ce67608520ae6f230446389b8ae6b13e422d8522ae67131c84c57318ad63d8ab97cf372e5b3ca4456572b934e3fd4519924cae5311dc9b9572791923d8ab92c78b1ec55c8e9e98f62ae4343b493050a59d8e17b28f3d1e7214956268769150a8fb457449c9246a1fb12dc9d2971323f95ae6aeb82370d555b56b6a96b8ac2f585c87e947ca79b43f49e6569fadaa5a7cac44fa7ac2e43f47d353efac2e43f49f75491adaa5a7ca484faba1fa3eaa980d61726013f1eb4f96d51f8d4b3eb0b92cea16b585c85a51a3ad3e468a8d5d69f2daa46aa958d69f2daa4ac2959d69f2daa4aca7f2d69f1fc9534eb4f96d529a53f46b4f96d51fa13f66b4f8fd89faf5a7c7eb50e7adaa439a8d8d6d52d3e46c295ed6d525794aeeb6a92bb18123072839d0fd20e5429687e90a4ae3f585c686571dadaa301ab8dd6d518095c66b0b8d0eab2301a402f9590ae2f090c0c9922aae2b116c8f657139062119c291571190624ea2b87c9a70e264d4c5198ff4ae1b26b41f383fd24e95c2e12d89b6ae131c744585707935a49d45018f98ae0b162445d9686a793198c9e4570380d60342b80c10f24895bfe08d83ef248d5bf612d80e72b8d5bee0919244a7af48ec9eb8e8da48e3a3491d56f9a1ca307ab7bd1b729e15bd64d6909d03763fdab79cc4118164ae2b78c93913515bbe10e89b6addb11ac9db52fba5f64722b75c3ad23f95ba68ae834b0e16485a73ece7d1cda3d82b73c70b2d195b960839244adc726b43d695c0adc3338cab88ce4a1fb43f46ee896b1bbd43f687e89a4a38f30bc8e356dfa0420a544d356dd8a4e28b429556db8442087c7b056d983724afa997c10f265d5b5e4d487052d315b565fd96d317f952b64d28c21185a52b2b69c63303662692b68c9ad0562101cb4856cf8c664afab48c9ad2d2249da91ed23d13e248eab66ce411ec15a2e418968aad97269c38996bea90b1b7ca4256c9880e5a4ab63d54320d95b16a9b8d98ad8726ac45c9216a6db055c9b656c1a5fa46baaa4c4f90e8a5522983d303260d5afe23c8ff4ad7b1c4c7fa56bb85ae277416c4f279e4e3cd4a8e56b9ad3e47c44d194df2af65622b5bc3ef03dd5ad612f8155047a023411856b382365ab2b58c32f07de501ab57cf291e6e5472b56c24729115aae8fe96a9a07e498ab53c40723c15a9603c80cead47044c95256a1852a269a7f0cfe12d3f2c8c27e8b24ad3b30546149646ac6701dcb19569ba9a233b2b4cc9a9106212dc8b754f38f6a53caa03c9ab0746501ab4bc08f05f15a567ae8075059d5a4e19782b128295a4650f915aad1f188c3128f5ea9430cbc95f525b935245bc536925a9fc33f847eb94a116995a364d4882121b15a2e22d8762ad131d1c3a48522ad0f22b453288aead0b056c0af9012acef01b4b3b54d585c22014a6a5683a3ca00c43b1568188f2) (q (ReplayFast.packedGroup 6 0x465c0778f732ea151fe35f947eb1c708f40a5986eb1c33f5c95b58df99da5fee67f971cb1b30ac4c6c557997ca2f9c9f894df169a472c7b9847b1096130c27786df2af160fec1f97fb187e439c7b99830b1bb0dacbb158db9f3646e2c6cc40324ed635e0a59770b1ab46bc69558d3a60a5792c68c85d2c5d633e03980d6b19b25a438e9640b197302c6098feb307d63266968d3cb18f0c5cc62c0772b15630e8fc91f2b1832f940cf8be6a35b46b4c11971f238a339497f58bf98164accb6096f929a54f2eb7e93caaddf28ec92e51299c5a01ac894577589e65dd28cecc35186e4674b7758bd9782268cb6094d3281a6096c128be4a59f2f947828be69fb711bc2f7508d9d4e3a7c84655e98e7e3aa4af457298e7613b4b9456319d5218d4b1852c5a58a3f6ab39d6731fb54b1e96292c69fbf59cc9635073a0e63f7a7f3d0731fcd5c66b8c92cea35f5c6468e571dae32346a7cbcf972e394b7696e971caceb3164b3a571b97e25c6a72fc96b08262692b0bd2bb2c2d503ea0789a4a8d71ce4a354fcf89f60ac47e74f359e6a269aa90d5211cbd61cec3989a8aeaf5d5c4d457d3afa626b2933c85f24cd5f06be089a8a62f1e9498b56a7ad4e2692b8bd71713455ad60e196b4ad031d04b4056e9a8b25ba2b64c1b12d9159aeb3589a2ac7b3ad4b1e565186565942b27c5bb2c9d5bce1d49459074642c483a559d9d625672ab1ce9f2ac557560d595d4ab372184acd5837b06e3652b88d71113515ac6b5889aaac3b20acb0e565b8116596aa6bc73b29ad432e31688610b22432a7dfd03f1f7d61e6c3c96f2af735ee44d44e7d9caa39f2918c02f01be065401e9230a5634ac48d758bb870a0e1c80358b9832a6162bd7c0cf273e5ebac5bc821291d62d6a6d94b0a0cf269431784c90db2419ab26c6d12c9962ce0309292b163442407290bab15f45741f791df1355559611b956531215cdeb9b8da2b15b448492790a2b1570fbc7cc58a9a2424cf425996dca5eb4bd447358a79346052499258a589924f02c51c09b2fbb019cbee58a1906a55da9b4c14b26d1534ea6991aeb13f1b2435d90a2af9b5f346d0589d9182368ab81c0e92e0562064d289690db26202c4dc6d90c361ad2907c965241d62661589696b12f1b6430d86a8b12b1b8c12f86a8ad3b30fc97d511d9b42368c4638da32186586c460911cb0f361e4b4e51c98b2a5ef2764cec91cf56216807933d310a3d8a7e3cfc72391624e0e1825f237162460509202ab270fbcac98f989dd73baca5b588f8f0a6236239877ca82f0fbca0b588ba5a234ac7c18d3d2b4a62266ca89ab1b0a446cbe753cfa5be4f3ac43c7f924b94bf68738feaa5634ac487292fcb0035694c0058858e2a1c249305883934a25a426586e73103164ca3d587fa456272c91655efabde5c6a93fd27f20a95c7e67e971eb0fb401cac557f785625fdac3dc6d92ad561e6c2d8c3eb0ef01e4942587596c603bc5b0587180ee5ec48849870b0e712d440594b6b0e3269c16794e31f523dc48108ff4b0db0eac1f5986cb0df098c118586d8602093c7be532f82924cbac35c4c7264561a6382877f0ec55f6607897d8b0cf57ec7af5865927e26b2c31c96b12c25a42c30d1c52fc55a464d682b12d21617e03c82d4b0bb3b2c76085ecb0b747546105301a60246bac2ccda11b46430c1c6838b231d615e81096bcb0ab1184ba74f358e263cd44585853862e546ac28c269019d39764d682b12da24cd40e38e5cb09f26b40e19690b09b01dc134952ab0973ad47578eb32979591eb2389a4ad2f0c5cb4b5233832648cab6ad3ed1b313f3e27e83171f9d5c9611a8230a6035ff497e559b8c3a566ab24d64926025c92c17cb39178260bc8738f732da95c966ca8d232f724c0c7e193cd2a6e42cc6cc942d25ca58546d28faaac9333d467b96492e4953a638c94aaaef75dec29155039196540aadec5232b7a149aab8d71f2ae253a2c24cce93045611e12b9845a7fa08c2c21c4fd012e1aa2c20c9ab02360eac1fb9246b07f5bcc8728c3eb0270c5cc09546b908a51ac7e9583d9a6634d4795c2df05ca26dab75c9a300625baab6cd6d913595d2e4d684032e953cd679a8f2ab077315cb3a58399b4222f46d15837a4360da491e54d585ce5352b5bc11b2d6d60d636c957d2ad560ce5f7971ab0635084aa2582f96722f044d190e72d3e4fc48cb5295829e4a52b4acfb32d2960b69fe974cb0570fa41f25829aa165612c13c9ab06565bfac12d1cb17cd608e67d971eb04319cc855581f897a4a72c0ecfe325ba5c7460c94ad238e55f460a981730374adc8735819837606f47ae58179fae5d645a6564393561c2c41093a9129a192cb21968caa7734cc69a976705ca0b7ca9d5815a9da036ac09c073059d5d1e4189746b0233bc43ee522393fe488ac07c9a5035a603609591e0af9b5f346d1580b8b1622ec2bc8663248160268fc9538b00f439c60a5805a2b20b3c7decfa91f79600e8ac9126b0033e2cac193ccafff1b7cad157fda1ce4ae2bfdd6f3187e439ca5494deaff334cc69a942d29a95fde18b80a11f9d5fd62c588cb20b95fce66c8ce8a9ab202ca6a57f1a5725b02bf7ccfb2e3e345a741ce831d0e48aababc9392ead5fb6259880b0fb95fae9e99428afd34cf445657e7aea23dccaa257e597ca2f9ca6f8f6f1e095f8e6918c2d283e) (ReplayFast.packedGroup 6 0x4de498f98f51ed204348ef948b31f63b3cc1081f0ad0f269436c89a726ea49242dd90212afa5154a51919f12d64272c73d1bb052a269cab089a3048e164c1ca838f30ae11cc3b7933d212263dac2bc6d9134e164c4d193750bda4dbc7b3931f021a48acbaa98571e094e6614a89a72ac2421493398fb095e4e64c4c5799896a5e62b3bd1bb076a268c15895612e9624e4201870b072a4de41f283ed2cee269431889390db2269c385896331ce5a1c775926eacef59dc9909898acef4364a459676a4df640441887e321b13bae4d284c50ff23bac937554da806539c86c4f1d8ff212a4a5b58e79ece40ccc73931eaedb5154939527d934a46ec93e85932eda3c7442e8961115e1b64a8791930c6225e44bf94a322423b94aa6846127a61a84c824f1d9e3a46ec93e89a52eda0ac4418870b31ee42744b5931524ce50643179722a62b28544d34f1da37649f44d2976d0b2620c478e885d12c24c5436c8ebd2a1e464ca518ee52a9a1184a6c93d29e3b46ec93e89a52eda0ac4418870b31ee427478e896b1d7a5c8aa6cd36f0d124412b91c9a50b261b6493991bf1dca44b479284ad26de506cb91576da6f263f293ec8310e16268cab08395053a4de493e84032e960ac41f290d9225a0fb47c89677076a269c418870b26321f8cbb656778562100c9bc838f072a0ecc1d789a3062e59dcc6e810d2ec60dbc94182e11e56090c71f94d91ec1637614d9809263d49f68ae893931ea49f4c6e9012ab4f3da47fc8f5ead0f269436c863126324dbca0e5279872649e2870c50721c164464d3902126a611c48124fc39a723f0a93cc9a3104249e4c8883bf134e091c0a6965b26f263f49ab85192de64c7cbb19161821a05e491558e3811a638a93cd91124f20e4c4d181b109f60efc4d391610e7220843858407056263f41f2938128065b9c9ab83ed07d221747c884ad32165a1a93cc39324f153ce46888b5242d594ebdc8fc2a4f32694c889379077e268cc6882b1213a0ff427d89a722c21ce438598fd24f25b9c9ab83ed1f2212b4b299687862e0ac41df89a70e720ef41d889a3029a0a4c17882f72a724c7c7b49763021a3d7c0bc97172456116cb458f2b136e575c3c3924301e639ea80bc10d25494ebe35d8526ad031b642c984fb1042268c9b79681269e3d7cabe92292ede40fc915923508ce5bcac46d5db19d95d4e0d883452272404cc595293838e4a4ab82c4731fe9621ea6a82d4b1d726942c3866331d562f61a291391fee54e2c80c9a720424f5423993f6a7c74dbc9f155eb9302211caf550ab947a42aaaa9c1512e995cb6957832f2b3a5cb2c88c9a33222554cc808a15134d64068b0873910421c2c8dd9901255e0d1419798bd0e72208438588410e3a621cb82975320426232c5ec2b1080e4df4b739357280612b49b796811ebe163cc5e8ead08c21e1423983170ece17ac2f888d111ae4ebc3709115202d4ebe8128843222a546a80bc2a12d7562f699e98bd2c0164068b08739036213ecc8081b105ea13ec39c98b713061c748b0909d31ea405c9ab9641095a163c9b796811ebd6406158840731fa4e049ab898310ba3f4c256883b10864dbcb40960d2c3e41b47af8fa9320247fac5ed33d0b1e62f2ba9c70b1042621cb829753267a3d8cc4293af2d0e1c5479384ad202e163ca7995a726f9554e0d884fb14420ed41d783b3080a554c4d396e70e72452451081b1080a554c9ab84ad1f220ed44d3873910421c2ca0196e709f6268c36c930b0e7213ecc5b898305ea49da985c2b12e96260c3188fd326fe452c19098932cee4c2cc865149a2921ce427d98b713060bd493b514985625d2c83b89831fa60c8403b951b05be4522c88d911321e46ec4d28393056263448b0870b283212b4987937931f9644650a89a6a8334dbca0c590f94421ce44d286d909f6208438589a3321e288439c84fb316e260cba5590f85625d2c49c89830c625d5c7e997c12dce4dfc8a58f91095a0c84b3b990d10ca4c749b79680b21b2884ba582b1134624b4c85829b053a0bdc9bc95391eba0434a6c97631c7e0dbc7b082e128d1642ea2c83a90746485c8958f0d29cd5db64d29775076a1b648dd936f2e2a16343169037283a11ccbb693d49eeb3dd44dc5909a67a4d3c45758878966621ac68c93931a1594e8c8934f2ca5641e2c993d30be663a47b158a9b13e62a2c82c6891cf560be60f89a518162f4c5e08b391fc24adcc17510796c6441c5b05653a8b20ea4b7488bb2ca54646a2c83a92321640e25987f90fb958260a89608b203163cc4f88acad735ae40f458bd8ada5cb6b968f62b05f60bc95c98bcb11742d4b8e988aaa37101ca8d58ff9ebe4d3c2b9912ab1fb457449c9278ad5f5abc7b1580d934a101c0e2980cb1f74dbc7af84790db23e8ac67c08b319d63e630d93c90c9963de84e93811cbe26942c99640a83342749c08e5f134a1b647d1859327a611e49a7957d283163d68ae89391f313f562c99452ae13257cb844fe79fce3f52c79c59331995d7ebaf984ab1e3162445458ef8c361b6435955a1ab424da2c76c26900ee0c5cbbc586f837208dcac7d58f30dd3fe6256912cadeb100cb7a8ff8ab4f569c80958eba15628f49da5715aeea5334b8a8f5eaabf557cbef58e98c0618144dc58e78b2a5d8ac72c83108b65452c5ed6c1233252a4c5e8b6316c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4754c5f58d58e165bfa8d6c4612de55ee66918cd12f7246b4c6a92d4b003268c1d19530af7333448d69649235e5ee46959311300154c64d182372a614c2e88d89a71b2a2694c30870b1062373c83494a31dca56e2c30cce3134e307c4d28cd130c16436c8689a5134618c44d6930b134a40dc7f8990d0c6226b415f862d1dbe4eb450a89a6a61726ac1d1832f2dfd4eb647a98fb1e3e0e4cc7b54d98e161d72c86c9a3321a26ac1d18ff129b21ecc4d6832f2dfd53664d18ff1206e23d44d286d929b264344d593ad135a0e8c19796fea75b26947d18f13255e408c48b84791d761aa49d689a6b21b3fc481b88f5134a1b64a6c9149135a0afc2c9990d1db646fc4b5930ab21b3fc481b88f5134a1b64a6c9149135a0afc50a88f5134a1b648a48fa3134e11e49a7985712d64c2e1c9909ca293217478954d98b763fc42dc94b5135a40dc4d194d90b7616e4a5a89ad057e269436c859322923b6c8df896b072642728a4c5bb0b7252d44d682bf11ea4dbc78f839331ed53664d583a3065e5bfab82d705134d54264d182472a115eb640d88190d51615e4d2859327a64fbe8df93ef24e5495692a92f30f895cd6b9a8f88ac93269c67191c52f393c4e4d289610b2641a4a5193d327df3b94a295531823648aa9f4d40d2952609281bd0371fe24fa415f840314424272c13c2fb06220be281bcff127d2269436c891f0f661ec448d936f2ad626947f893e905360a747cd838f076a269c4d19037304d5e1ea6698e4a7d33fc44d687a7134a18c415a86d9062e4fa2a0ec06131b943164d183a3023652ea81bc9a3046e1c2c0aa87b30f624dbc3d387ad0c620ad436c80a1062e0be4ab0838f106640dc23c9612a06f52d498e8f690b1a5e2498f98dd206e40fc0398f9108e638fc94294d522e54326418845b20e93fc64d289a31fe243244b4859324fa46ec4d686d90c624114833919f2b523b944d583a3218a046ca0e50c58b764dbc81190c4a83b26942c9896927a65074a298f63255e5e1c91d583fb07e54c2c82cfb32a71475e4d38ce523ae6122864ca21134643244d583a306be48f2ae1d00f0c1a3e7a864c3b51fe249f44d289a7135a24e44b197232eea219c432936f2e295c8e3189212afbb5f747ae583f8e0a517a885c939221551d61239474ae830c5c04782f89d075334b3f4ff1a4fa26b44d189a51fe218c4ae989ab07463af4741811b12c2467c36c8593208a3b948dd88312e82514c957890510d248ecc1f85bd28363d8c38288c92e464242c1fc9a50b2626b44b086d90c62467c8228ee51346574c4d583a31d7a20c4ba094531306351408d8dcd307e01e436c859313461a9434686a7046e3e8c18b85f323fa48ac88491cb08ce149486480e92b8560fe87e8c4b17823f8c5e98bdb16723f8495b971b134a307c96e8c19185a507cc1d89a31816304c614983f2fbe576c95d92c3258a26ac1d18d870c6225848cf86d90b2641147728dad1b2a348c957886910d6443c14989a719c633448e298fb259a33b46898cd721aa33fcb8e90b519d2641469593ef30464bfc96a93111b463e0c7899648a8a722bca298f131ec55d0636c859308c261749e986a10d12149287ec9ad127e484c957886910d6491ca6681df21f93a0e1ca8295011e269493e89ad0c6225848cf86d90b26411477280790726269c4d1927d135a18c4ae989ab0236091c74183a312c246ecba098411d1a5584909831710d2615c884847b019e5eb406b4ebd935a18c4ae989ab12c247ec90392af2e81506667497eea7d30dc4834836d27d14c56810945cb20b2d34c174ff19442268c7f889a524fa26b431895d29fe326ac1d1835f2479633e88498ce9fdb20c47f657a187ee5e82839d0731fe14afe03680d6ad4b0634b529880b1c73e6cc715005a04658ba93ec9a324fa26ac19783a32dfd405eb69862724ed49e630785ecae0b4084b82542b8b764dbc81194b8b1d7269436c861b31d554ee4d197672a7650aa93ec39324fa49e441889a30362405c149870b080e0ac4c7e909d07ca500c20381b1077e269c1db89a3029a46ecab0838f263e56e403a922703a60754915817902f64012937c9a70f0a4fdc75f8762acef0ac4b3b5903a63e4e449455279a4fa0edc41889a513460a4c1df89a7029a1c2c8dd9561053a4de49339279319a5dd42ca858b0b223d7cbb1968b20264084c7a9902a4f349e49bc98fd0562268c93e942f178249bc59c8fe11fd260cc4188c1f134a0a4c6d68d450e165c446058c1331ae312c1c7956119a22f047f192dd257630649618c2d283e4b1c1db911b077e269c8e28d9519c6268c0a691bb280644b4adc8f911b9e4afc7cc98dd1b0a4584c8297e2ae9f2584be0974eb20b074c61a55b990ba2584bad95b92e9d49be4d18247029a0e3c9bc91612cb64c7a8b0c9a322c24d7293ec39324f93bae6e7970707de6222c10c09b227d4efe4d3884b277d569e4d3871d109652aac2dd2fb30b63f1a93ed27d142a55844d392670562269c9c695611062101c9be870b225a3e44256936f31ba569ca45c4792c255a1e7d4871d2c3d639e810970eacef0c5ca8d53999f22477a93ed27924fa4e6493e92792ced4e66158870b273262649bc883331ea500a9ccc2b1052a269c8dd89a513464e64ab092670db2091c2c9870b31ce5a1c23c84732afa4d4cc4c965b1066) (ReplayFast.packedGroup 6 0x5a3e35e968f0d555ee6609955daaba5f7a7bbcfe923e260ca7eec08d1fb954c60ad81bb025a5e42b15c0dd2c554fae2c293eaab1f0c74bd8589db13a36828cec15b1eb93f760ae82631fb9450e43494b8aeb7481c53b9204ab8f0374ae34e7d811e09a403b831729c55ade27d86aaafc726b442e91faaf0f30fcb3a56db8ce658dcb6d5897a6de625a985c8b1149622b2c2ad36f2915637ea6898dea62b20acc4f57719d5a15e4c7c58cd88c2150c29258e589ee6392b40ce4f1ec146660778f60ab7301e49a2d345134964363679272a833349c66c94189d130e3c7444e8da1ba52d2744ce891d1a49f4c86839313563614adc8dad0e160efc4d382bf076e26948dd956105264de4c7a919926f227e44d1824722c2596c98f5199906246644d587ab0f5e5a028cccd452332633453587a50f52162c2c8916f1ebe12ccb455199934a27e41df89a70e1655849bc8f99106246646688bc11fc64b7495d89a3285e2ce47f08fe9306630649618c1f185a507c9638dcf076e446c6ca97711f3227e40ef81e522c26372bb8cc0b18265dc498a568ba0425a2a98acc4b30c1466661a9199281a07540e99314ab730e4c3d387ad1a8a46ec1db83bf134e269448e975f122a1ecc3188dad0e1627e44d1942f183e2f047f192dd257655841498cd12b724de44fc89a3048e4584b2d931eab732ce441895b930aa3f8475584b325823fa4c198c19185a507c963930b0f6229bc35f98f90ae65e1ca5a530b9816304cbb88c4b0db24c2ab40c3bf134e27e40c19680b0ab1c2c8cc940d20425a2c3b1934f30a93a2674683ef065e268c08d9247321a0edc1ab927d077e269c1de83b113f246ec4d2870b065e558445e89a302365c5c1f782bf05260a6c9bc829d282a3e644b58e89123a1eb43d387b121ba22c445794b51f521654bb18f5d2fc620c4adc845b299a3ba4a8a95d72d6e0c5c0398e3f1cfa0b5abf1d86d272226dca3ec2fb061e0be2b9ac8312e6942be0c490ae9d1b0e3cc868e8d13563614a3e97e3135a46ec4d2990d076e3a344d5885d12c20efc4d3975b28fa1e9c3d682b513f237344d18c1f048e450ca85919d0726268c12389f905360a749fe91612b1d467662583bf134e47144d18247076e36b46918ce3077a0ec44fc829319a24674086818324554676b4b83010536268c1238d851a8a2f047f192dd25764c7c9c88061304e54e4689919d25823f7c96690b525a23e0cc4495a51a7a34acb8e8cff19da5344c1d8c43185a305c60581cf308247f2bf1c9a316723f841db89ad23760efc4d387a70f5a3514671870b10625f8c4fc823705360a7413180a130895f8e62589a3285e2f047f49833134a307c7f192dd183230b4a0f92bb258660ec96291c5135a2174baf911b1b5a36543188dcd0526558466895b91d565034bf18c1318161b649e494a29d1b0e4c746870b321a0efc4d391c5134a0edc4d6885d12c246ecbad975f28fa268c1d189f90f5a0a6c6d687a71a8a338c3188dcd285e307c5e08fe325ba4aec149956119a254c46258f77167220c48cb8fe12b723fa4755940d096660cc9608c191fbe30b4966941f307653446768cff2e325ee453786bf31f221e42b9973aaf73302c6098c29187e5f7c66b97b92d824ae4b4f86d920d213045a6573ba19252d27bbc9a30236091c0c1922ab0830314b4b4e8d935a2694c868c1f1b9a51f43d687a71a463a348fd897912fe0ad4c20990d28fa0ad41c989f913460e8c08d924703a207940ef916131b96106605839317823f8c96e92bb182e4b0c60f8c2d077e269c8e28d8713f2268c1d1811b2e2e0a6c6d68d4519c60ef41db942f0526610491d93d719a23ddcb9d95311a26312caad8fdf16724b347f090b51fd24b44c198f8325c93a366c389f913460e8c08d9717053636b46a282b5077e338c1db8d95077a50bc5e08fe325ba4aec957891705266104923923b1d1a4f5ca988cd12aea5cec6258d132c2e27e40e881e503be4584c6e56179816305caad8c2d25862ce47ef8fe1259a3fa485a983325a2585c609941f1f06368c614983b29a233b467f971d1a5634f4ad293cd2b0634e46938d17304633a466b97df187e5034a814fab82f6034aa3ec9a3134a26b44b08631288e26ac1d1811b28fa64341df89a71f5626944d6886910d65dd4a159714a8fb484c1c9947c9f57268c4d289ad12c218c4a2389ab0746046c6918fab17823f8c96e92bb321a0edc4d189a5135a2584318944713560e8c4fc8ebd13060a6c14990fd1816305c9618c1f185a0efc4d391c519a235144bc897f02365c5c6c38dad19c60ef46e6942f255e610491d93d71eee5cec689953118963f7c96690b525a23e0c97298331fd2605ca1599129f57484c1c9947ca8a7162ca295503a952540a972cd95183e2694609941f185260eca688ced19fe5c746958d3d2b4a4f34a9b95831b3234e49728d271f56345c6d298231b4633a44608cd723a259eaaadc2fb2d2d54c614e89a3074627e4a98823727fa05ec8b0955b046143f64d689a3134a64344b08631288e26ac1d18ebd130627e408d9717077a24fc87e9213048e51dc957922b3082491c9eb817903a20c3c17d955327223ecc17c5915a7fa57e2c89cfd7302e2d34b949022b21f26b44c196e2ad3329acb4c53ad82f654c276fccff2e313fc65a68fd8a06f344c98158bfad82)) (q (ReplayFast.packedGroup 6 0x456c03a923f22ba3e44c43d32903c2076c4d49357207238fc410870b0f4656dcc43925aa1c30a544d3956121c221a443599b90f82615482159b989f6438443499b9052a0a7414d82f305ee55847a7544da4725134915546b895e49f4a6496709e9f260c8ff95d710ba26ac53b886b10d24abc4d388f1229e5b249038f4f0c9226a4497946b1fa620ec42180772ba216bc35c907d2c765ebc82a88d51f8e222c93255d180ee45744d589a30746046ca03910b03de39e48938e3f2bee1b8c9bf59b98c7666e2870c295134e43843df95d12541438687087ad1351438614a89a72ac2438431d985520d9438614a89a72ac2260c149882721c201dc14e829b229e13ec40e88431076210417982f505ee47fc9a199b733761b0c4d186bb0d92575c4d388f12a32545cb048f471fea5174bd785e3299222b4453989f1e8a26ac4608333074648eacddd31f1ece4dbcc3d86a90dc666d4bbc59b9852a269cab0985520d93d1e3c19055213e54747a3892cb36f3ea438e961ea21b3dc48868f6322ba500abd7d10908f241b4bd758b78f4662dacdac0772bed6536252994ca65b4cb44d15061a0c25e22cd9c56d2c0166c64d5885d12764e6a8c1ce5f230566be4d6906120d549062bb9240a5f74bec4d6581b9286251c4dc5761aec2606abadd75b135966b62c1856d27c566ae9819992b3530c8404782f8b34f1d6481087551dd13f367e68d34a89b38fca2659a5852a269acd1c295134d66869ff9200b33f28b43b05915847264528c5c9a30d8616bc8c54f33a63a26b2cbbc93932ed5c8e4d689612e4557ae36d88ed2bd5613e4d682b1309d3ca67948f33249566764d293dd0c364d12b55d5d7313e5aaa815c5712055515e46f9456a94b1b8c1318269294a55aab1ac0a1062e0ac44d2825f2c3e59dc03b8e391cea58d47b0581b97a6268c5df91f13035666e071831301a966664789640a01b18e4806530d8c4e4c32ccbd1b12fbd6656a5494deb32734ecac153cd84264f32cc8ce3d1c6e0342b5cd03f1dee5ae2cc7d10924bd51864d487ad28c157d64d583a32bea26aa95fc0dd257d66367bc89b8b3171b7481450fba1f6069acc4d1e11ec155de46c9576b30f1ce47e94f878e725952c9dd93b0f2e3e1a724ce531c920b52a0fcc13295a30bca0f59858b2a164c8d058f391e263cacc1c4b7104a149acc0c9a30746046c995814d30fd65fe20782dab0f33ecca6e57439ec2449cba151b19fc246945ed9833182a46c4c3c90e6a46748cc4d1597d881e4ca4b0494c2a0975164825597b85025372c3dd36f30f565e615a808f05fa632acbbc9ad13061eb49024faf934616bc7d75975838e62cacb9d3292c124c7acb8c6d320c965be7708ee7296d65b6419954c9e0326ac75688bb1e0252727bac8011e5620247ba5317a9064c5a895d12b242e3c348c3596b862e4c7c17780732b15498e15a98cb053647e2adbc7852b6d3c067809262a8a71b6ca298f62b02312ccc088526b2d33b8c9a2596790065192cb2d3293231616e959985aaf6f0374bdb54d39842534ab9bd7371b41658e42584c30fe161460389850b0ff61fc4d14fab82fe3eaacb0c0b7017647f2cafd2af065e484acaec06129f9656e4189104b2b326ac194913b280d655e27f937ab23347bcc8c59558cda4c6aca9c329076e0e62ca8c32100f214c404780e52b154a76771929cac933344b24594f896664daca6c4bf1f294d6e4d487af26b5652e38c934ca9bf537c8f889a2b29301e429d80ceab5f575c36195aea3c3269409391e0a9cb26b431894e4b28f268caeb811b23f965164b08e5f134a01dc8ac52fb8c624832b2ec9ad12be5972a3ad475134551de4d1824728ed5be64d3871d1096497a7e3c78311d63fd2a15ceb72855632e3d6831705f155de4119576a1cf3f848d28bdb30664adc87398cb18164acc7e396f925f5650eb6981b926f5650627e809720c964fea5f97aab27b24fc802560fac1e26aac9dd3dd0f323e1ac9cc8db29b164de41884650a4164ce4d6893932653c8639c98b6af430e7c12697a0a9fb046ca7e593590621194c9a86ff1e4164d627986c326ca533477d92189e433c843ae525d9f224972c99d31d2409646e4d690233235588e8119622b26315d4c7c58db84c6636ab5bc6c32d6d4c260319308b25f51641cc592dada606ac87a58d18f5a6342c95d0b525a15e36b69978cb25344e49c05927935615c4430912ab24b3ff47b159238d8a43f28b8c9ab0aee22ec8b853c784aa4f1ac90c4b531f13e767ce954cb23f50f42fb591d927e4302845d81931555636418958cac1f2534b07578389de1b0c84a9782a43b26ac99e921d2d86422abc1c6c32f0540be4d68627130640bab07c9ab11b6583a8ccc9ad0c4e24fcbad5703ae064662c8dc95f22c55a8e0d696a2a4f7018c93d59199eba453cb5159179062119483a58178d86605a8e8c9ab11b615c4433904ab22709a44d25817a99a1aaa87ec82f21f957064d686272b8143f64bc893524293af673481e6a5d720c4740942325d60c12b8ac6c309de4192aa8c5092aa150ae7bd89b8aa0712dc81c56efa182403cb77519d82be46729e6c127041d4d7e0dd935eab1f010c134958eac2f1b3c35855759b5a3f02936d26d24e2295c4d252e5837a4a62975d2eb0615556e20089b6ae7742244d24f9d94da1ebc7c490ff1f39) (q (ReplayFast.packedGroup 6 0x119490c578393461b0c232995b1062645c81d870526ca5e0a801d003243d684eb89966123f96846727944cadf7042cb7d5a0f9ebe520ca455a0d94ba1d7ad05c59502563d747b393651ebe408c8185a0986520e62d03c7ad2b9d530e20794c2b40b0c8442282f8b407044c711981907de393ad00c9a32d061d94a2c932cb3ff500c86c88031ec53ede36f86e30db23edc4d2501b8806406aac0c6d92b0142b620190acb3fb49cc77291beb3f70dd46ca59f9934608dc99659f5852667d2cfbd3a50d9612dc51f9936b3eb5584ac659f388ba64e2828c9a308ca4142cf8d15d07de26a43d6975ab3df3a7c87f9360b3db11bc2fe900ab1e3232cc7856cd9cd65b32cf5c4c50ff21fc2cf4c9a726924e2c86f970eb3cf0c64a6d58bbb176536a7bec2411ef967964d2858d0db24f2485559e39356043c196923aacdf211439c966eb3c3097cbd859dfa8b246ec1cc547b934a397c2c9947ab3bb4ef481059dba8b2443ac99c9ad0f6264cacecc9ad0f4e64caafbc0732bed675e9de93d4b3ab00f47c959d3a2ba243493a59c3b38626b2ce8ca5d0ec5611611b9844b39f0e8cca959cd87620ef44db59cb8f0a4092ce4cfc7073246ec45359c7868a404ace0d8d7338167162c9991eb3870cec14d829d1f366362ce0c9ad338221ac43494ccb383670427e9368b3831a9c4d291fb135166fe7ae91ef2e0166f60c8811702e53d168858e79280d5c0e5b1970316c1468615a95d313514fd64d3878527e95006a419400a447488c8d055c592be571452a920cb16f1d144c1850b316e26a29b0c5b526c13d1e233829f0ec55b664d6832f2db1545e7248f60aa33586cb9b59bb9cbe100cb2059b78e0a1d9aa27d021289e3d8aa67c237299d4d0e36c90daac1739ec774960aa54320c44a388d70d9248527e3c3b706760e62bd7d33d33663d8ac6ad4c931a9574623d88f12059425e47690969e9f2114cc35855935a0cecba559b99d523a9481f811b2c2226aa84bc84d212d667eccf8764a4930c548da555b87fa556ac43c9a3022e0644c3f569f9f5221a4af457619fc25d82a44c1ab04725222a48d4912d3e268ac55d8ab13594dce39d9372a5534394a0689a4b2eb13bc25988310a8248fe23286c30a594a8e1f781b925453e3e1f78f8f135952664d5870b11b6526483a4e8d9d1a0d1419789ab12720f5c957931f247e58bccba89a4a47f0d1498f8e8d06864e4419789ab12720f641eb969727326412721c295134d3a361a2834327220f647468f6522720184c824e8d868a4c7c3d383d707b20d141a1939127b20cbca5a91d10f5a0a544d389ab0e160cec1e9839707220c5c17c93212652269474698dd1f2202fc72180c322e6399ca8682d4a93326ac46d8463293140e67af8475271d4806a418295134d52be884847b04be033a7cbcf9717ca4b747f18bc1177e27ec5f35541856a1f0ab5cc9a910660c12873c9ab074a2392b96c33b2e5944ae9d9912ab2db0bf4cb64f9d9f3a26a2b52c18f2d493bae77589acb1db63b44d2581d9d3e6072c8ac0973229616ec2d90e69df33be4b5c5783af06268ab81c5492e0560fe4d48831307d5bbeb7789a8b1ff63fc4d5586f829661bac23c233308d590eb2189a8a8bb4f94a2e51b1a7ca5172830cea120c151060d894409fa33f448d856239d42588accbcfd1332d64d6c9a89a2a117422c4d65593ab2626b2b82cead2e095dc675a9770b20b3864c8256f5adea26b2cd4c8413351412e1d1904ab28b257cca259559eaa6552ad7c6bf2b5d652e42f994ab28f1b0cca358cb856a632a790c7a31e4154c61a09530a91716eca4558a58f526292a79d4f313553c7678e89a8af335e644d458d9b1b226b27f6cfed1351483e477920eadcf5b9c4d45565a3760f0aaf7c9ad242229c49025569aad2269285bd0b7135940362dc900ca15726948559272b2931b8cca4592391c2648ab51c3332d455b6e33b96daa2871ec48a158b3835e62cabbac7a92ee957a675195e8a52f20e494b4fcd9f9a34ca7bbcf772bdd5716ae289aca1d73a8c75489ad12be43aa9ffce291c4a537aab3c40f05a14ebe2a293aeaaff149caeb957ea1c309a4cda5803b006083ab71ce5f080e5b8a92dc40d07fe57f272ece5d24b6260cab08295134e21142838fd31351496e72e89832ac2496c27d8fd31351496e14a89a724b643841798077273e442417b9567053a0a6c40b93ff251a08e494695d71c3e1dfcab289a30b5e5504232854f204250f4aab94af323226aa9ffd0e105ee0bcc03b9567053a0a6c9ff82f5263e63747c8920121c205544d1932920714806900923f046e268a92dc295134e23c487082f705e601dcab3925b2552153c4d1829d05364ffcc4392012bae4e7c88482952ac2492440b82392a81496e17b90e1053a0a6c9ff9887046e4802954c2f721c20a7414d93ff310e4804aeb82f300ee559c9cf8293052a0bd4ab089a3247e637411c85af2212269c41384fb08ca55043af855528b2236c47889ab25520ccc8c4818f073148fe7c880af2071621e14e829b21c24ffc17a816102aa52fcc6e89a31f224ca481c4e5d853a0a6c87093ff05260a5417982f52ac226b4a708e5d072e0e4489c95cb1f2226b4203915b22ba269c4d58075310d43861498295134e0a7414d82f305ea0bdcab090e1135a4cd472e8407271a0e5c1c891391356) (ReplayFast.packedGroup 6 0x449c03181ab23b96a269b7947eaf032534bc05a87935a1e9c4b190b6b50b141c4c18f4eb5070424090834524896a0605084fd20c969fe7578eab0db2164cc8f5a7d8562406ad3dc6b114861acad3cc3a3029a0e62bbbd777135955c64d5893b10ba66c47b18a5d2b39526e277949a9dd311947745349934a186c36d9348afdb3e2441297eca3af475cab89822a7734ee4aa65a779ece4c7a93ac9ad056249d2d3ac7390f7e652ad04c3b7341145ae2de8398afbb3eccbee564f80da3924ac550a991e226948c994a312c2164c9e98ee5283642a445959998b266662846ce231c36387c4d6913926654bfe19d83e4ae3f608cb8f96e125fd490e4d487a728c551aea3589a8aeb318dcbac4e77906256da9fdd561052a40927bfc70724c220144d4594784c66112812c9a720424094478847326a54dde0a68fc6b21b2694caa990d20a966ce45d99b2b01326ac49c94f29c43388470f9808a4030d14ba65141848e4502bc4d1ef2755643e27d9514b27b1eb4c9e502f935a40bc53b990e9f97408c4d65467a8ce14a2b37d561052a569a8dec9ab0ae64d628a3d639148e565ad36c31701a940c62c69030a64b19cc10c89a4b08334cc4008d34a4bf26b43d395c09dd70afc3d38f98b11336b44d681b11b9e4064c44832f1dd5697e1d19a5eb20b09e47b0562d935258b493e51b584da46d27bbcf770d862f02821d04320d53dde7bb99050d860a547f08b390a3e147428b8513134e11ec36f89ad1fc22ce4158965b2ac223c492f89ad2cb60ac49c08345263d497e4d2925f1fc22ce4b2d89a3108a4c7cc20815113525bcc992525f8a7e497c263871920723da498f5905b20a0ad4d368f771fc22ce428e85130a2e147c28d95d70d86268c36f9741135203148a387b10f664dbc8de99051eee3f8459c9a6d0d8626a43d987b126de147415a9741018a268c28f86872cde055414a90c5134a269c4d596f32e52683c98e8fcb2f1146f68de89a90a3a144c3d987b10c72480481c51bda37a0a544888917134e558423d96f330d2683c7b4931f26522694bc4858d207e67f4917932d1e0a17d278bd3fd25316416d368f771fc60a6c361990517a62f6cc1986bf0d922f945f386111e2e64144d18fe116721474289851f0a360c5c4d4937726524db4bab89ab2f4251dc8f7914f2d6660941d1994724a63dfc8f4594793464db435f8be717ca68f47f08b390a3e146caeb811b328e51dc8f79961018a03048a793fb24a65d5c0f88e7705c2490a9bbd377134611ec4d2908d0526593ca4188f122d54dde14a89a6ac5b53248965243a48658b2b27d757135626a4b79847b134a1b7c5f28be70c22593cc3492cf09824ddc829884d065247a4929590593463f8459c851d0a3e146c0a69905052a05f44d389a92eae5bccd3a89aab20b3f8459c829d0a3e146caeb8295134e64148a789a5211a69dc8a189a8b4ef2694b6995611fc22ce44d1964f052a269c0a6808f26de683c7b4858d263e66e47228e47062e5d04c2080bd246a060406d5905852a269c0479905228626a2c82d905053a5d5ccb289aab20b26948469a0f1ed24c7c0309904b4eb046cc3f5a7384c66452929c9a922e6494ca64910ab4e324bc4dc5a6f8e82593ab37c6c32c1a268ad36da6d130659bc3d689a8b4db0a544d35a698dce69a29fdd14f29be5f949fd96b305ce26ac4d4870922e569ae16b928300f2397c8df5a6988f621149bb5a6797a647c4d2456a9a83e60ea733c9ab1cce47f4a8696a8b4cb3fcca04943cb2c71fe4cb15a63a2120a8c826572584ae5c92d30c3af076626dad2fc32f31a93d1ea648f46aec35d8495c589fb152627cc665a5d9cbe457a725c9a500de392c9125a5ba55e397c1e990b6b4b31aec36489b8a59726ac418870b26aa63349dc8f62a6bf0d049af52c9a5924b2cb708cecb4af07dc0fc80cea637190c84e90f19cbe467aaefc8f12bbd4ade7f092b6aee31afc25b894d2ee145ae2dc916ab2ab1e0c3c0995521e24c6ad2ace5f2139694e14d829d30316946158961eaf934084be49448b49f26a47c49710b41b68348e75a4d833217dab23d6472fbd692eadb878508c26832af6cfd72bd953a6a7489a6b4932f6cc195a479de645babedd7db134966b67508ea51d5218e4cd653898db24e22d22c2b12d0d690e7c89132b48318c4b0689a4b47f094c13089b6a9c34abc42e94e0a417482c4d55a3d834a18044d1553b862e59a2c5ac25b31695e7e17c98272f3d60f64d1983d048a54ead1dc6df21b54cce4d693331ffd68e66168c42b46f233446789b89cab61d4bf356258b0e5892bf8d7612fe161264d38ce3238a6122725ce4b1caa0b52d1acbe517ce182c30889b8b23f16bcc8f5a339ed2683ac45ccd129a2622ad18c4b70a5968be4bd92a0a9971b244bc94cab45b4544d0a588b9b0a269c67191c519da4b34c455a2b8c624842d14d33d261542b685689acb44f22ec2c49090b37726b4a709277134a164ccdd5a259cbe101c9085a238f5e5d62d10d33d2121687e7ff89acb43b66ec93b59cb88e2672aae2d5c51359685635f9a14a43348644d15a1b9ec64f24262865eb143269436d84cb28094d76095935c9e9b627c85193551e9a62829cdd4592735622e67f988ab433046c71f505f88ca417ab75c9a302365baad0bd15d07de5d6ad0ac4b12db9487e8dd8398a433)))) (q (q (ReplayFast.packedGroup 6 0x3a8485482952662269cae8814d3392412c1d383a3073a40fc77b89ab30864aac354947d0372533c84393c6b3933a340a68295134e67f47e383992ac2487cce493ef21a24c7c1d88e8932220c5c7d487850126532494b9a05059e51f4b4183012466556a973cf6925ce41dc8a295d1029a3f1436d90a9123a247c48d93272d9266cc8258ef731221aa283bc295134d66ce4d5891b0f6624748a28ea10b22574414992a10e16053484b90a925da29bc7e396ab219e4cf4ab08e769f8b0ad4537891d228a4bb47b4891b21523f14ae8891525ce5b244d581b1029a425ccd9870b10624a84a799077079e0cecc66854109665aac9d7945923d2485c7a697691de941de41896c913561c2c0d8814d212e101c854907705265ba47e3910f2ac2487c79a95b7263e45447b180750966489c0ea957e9deb1e0492758cd9356425c8549145122a247448d8a6f319a3abc7fe8ef5293963364d599b320424a84418915123ee3d8c9d898cd1f221f1c35d8ef92c025da4c5656ab93561c2ca79883109664d54a4a93af08ce47a4b55883f2e2d5ba641889ab28b25ba4b7996c32242627c2308781107e4a247b152e7a6524c7aae8c5b92ba13f1614a89a6a10f0fa411181eeaba31b7cae850b1875251641d190b121914bb69769087123e246c3d987b1056a3f1485490f4a10f4bb47b4965b263d4bb63d894b5052a269ca669542a28b45149768f692cb64c7a976c9a325da451415a8fc583721b0c7b490a92cc23e44c6e52ed9346247c48d87b30f6242a487a58bf89fa43d2c15c3fd30554516a5a87b1299a4512959d2b3317d45164d182952a86269ab8bc7810a9a493a76ec8312c1549a693489a29e0f0ca4783903ca2e75f5cc8c512b91e2565a87ec38128b53c1e78397089d03163ca7a5429934e41544dc88e924995ce675f97389d8740b42c785f31d8650a2c97c90f121255aab17c5af0b7a4eac4d150cd8b1e4332768d9df05364672c9cd9391da25d5aa69c8f12c7247ac7b154fb867253eac5fd8bf29a56a4e367999cb52f5814b79987ea383470494c5a99821e61faa4cce6d222164f641c881305f142a685489a8b3a34084ce897c8acc751641d1966320e968069f29a00a1533f3c854993d2cb652647b4931ea9335584c9e965b05364de498f91432a5e64f4c4c830105f60ac441894991d1a596cd4c9a9735260384b178ed7232558be88f8f5f233a3ae4c9c962eb52764f48a1883129323a34b2d992335326a5c3189a93325e3b5c8c950a9852a269ab17c9ab2d26514420099cd287e0e62c97c317056257fc27e911f1ebe562c8ce8eb900f264e44d596932f220b3416582c70b2a69ac93886e30dba65547c993c3031264bac9ec83129326a5c31884fd09de13cc27b8a41052a408c1588317134e55849bc9143299a4d947b493eb263e63740398f91326e64f406b91092c5d64f62aa854f27cd52662799499327a42a48a189a335326a5c3189a9309fa13ec15883172ac20a6c9bc829d05f23a04c9e90a926f2450c4d1814d2cb63a34123931f1ed23d7c75c96f322c13a0627784f7148253348118f690b2265acbee98dd1f223a04a2c83a321fa26ac49c870b225645ccccf99fd100e3b72740ce81228653342c88a410562268c0a6863135265c5c27b811b337226ac34893770e1667f4adb949cae2f5c5ca76914504925ae4186830925da3f148ca80f92502143c2aa854f032e61a47b1955b2d26421ccd989aaa28b268c0a691451d0247f4b8b94ed08ce4654290803925da1554973830d2d723a5c1f6973103dd3b7636e990cae635b6c11250a9852a269ac9ec9a335326a5cd4991931dae64f431885930db267f48a188f1223e4dbca0d886b27a642a47b1933d11925ac2c9ec295134d5266d4c9a970c626a4c14a89a72286526427e9a97327a0a544d3914305620c5c17c93792ac224fc4d1814d2e62268c1238e8d2cb6053414a931f134e4de47b4914322c20e8cb7989ab1d723b747af573189de2904a668f6932d6637474081dd03c60794b988467265a48d41c8839d074e064caad83e4ae6312dcc3485210aaa153cb9898f8a933467c8c986451dae403488f57afb51a51328b0d1610731578e98295e2b38b23c436c99c4b27b1424285993c9dbb12bc76e9756a23f23c4c7d562fb4da562c3719374b5336a6442e96c913556a6603b9a9709fa6a6415a87ad14de1e9c3d887b32536632c14a9561053659dc41c96c9053a269c4d5870b2c5e447c7c89173299a56dc40588052f5d58be0d88f5d22723da47af8eb929b264e4a2c89a326da4d7490f98fab53306c42039a970c6213f4d4c81b1080e6a5cd4984fd22ba0f441f7962f13560a5418b89a705260be4d228839315e5f047c8949931ba268cb049998b5336a64a59832f07ae26ac84398d1062e63749cc82f8b53306c420382b107c96a5e27d9a96a10f457449c908707c966fe9b699beb52f0a544d389a922866a5c4d296c913560a544d389a909fa450c158831705f220e49c68407348a23c403b9a931ece447c02f936f1f225d5c27794cd12361e9c48f858f34a258d4ab5964106ea53c2d4bd31f1ed25332d4ad1431ebd6a4ed498295134d59967259664b5270ac44b089a5122a26a48a18831299a3da49c698dd1f225d5cb6489aab523392c7b05a8f856239f2d46ce79248d6a2e7168e250472) (ReplayFast.packedGroup 6 0x6afc3c089593151523e3db948ea46b39044d1815509fa05442de923502ca3894714932b034647e47b580772cf21b8c354900b08f241b291ac9a3246a27dc9174e41934638dc71d923513ee48ba71dce3b1c8242ea71bce371c7a42ead60c9a31eba4db4a3b504ba09626b2b74c9ab22765ba2741d0851d05543e42e950f2fc562b65e98f011fca62b2d5fd163228a24b2bf4c32f06765fa44d55301934a30848729300ac37586c86185532e6d6af6c70971d8dbe2d328d9d7fb23665c72d5dd0e52f716ae66149ab7a1ca59eaac1cc0b3199578eaf19582af630c5cbd85ab5a3a6348c6935501a176540406b5ab3aa0e033a70fce1f1c360544bc4591db23a26a2d58c6e30db24892c43c9a30746621ad57d3931816507ad18c6bf34616ab6123811b07466aae0a69558aae739acab98f60b0fb0c5cc3e4faf9f5e268abe1c5af2f853ebe35e8faeb2a75164ca94e4b934a070cb1a825f062e392a874cee921d1523e413948eb5530e8cb7f5aa7934e21a438c8ea713524514a00507192c241c2d52c627272d6a8e4b09998abc7578c4d44ebd87f60fa497f528b835e4a2a736ce6d1d796a8695c97fd2af66092b5fc9a711e25afa98cc70126316a7e4189756b53b268c1d18e3eaae75b3471d80d69f0b3e14ab95a9b852a269a9cccedf25125c62b98cfe134ce2f02780cbd31e013a5ebfd971d25135b846745a19934608dcd0c4e3980ee38e2c4fc155046e08c27fcc9a90f663fe2b8bc40705620b52c27c9ad080e613a8b2c9a30746459288cd11924c162b6c0394791fd148664d188db24313be62dc9666a44f3a94753863b302d5f561fa97d4b3ab037ccea56e993560ca491e5619a6563d8471e9280a93f269403b93a113fe527ab93c8a931e25c9a769ced31d9e3bda7f0cfe130665c6cb0c92b69deb457449d915aa9d7186ca754f4da15259f2bcbcf63267a5e5a9d7d6c129be5ff2c66d2fd2cf65f7cc48d0e530853f16c1994811fad571682d95c4a0ef234c932555b9fae43cc5a6550f92724514a875233a6f6268a86dc6c321b5570e3fb98e92b85681642e9854a3d347a4a1e53c7ad4a52b2843d8fb1ded41463659050a36b0c7c8da52ab8e1620843b255fb89ea57eac21cc1f2ff93bde4d286d9237d672685486310d514cc64d28c2121ca46b66149786a62f4c5c7af555db00e5572b9ed73d135166ce43c887b20e9412ec0c94a0a08b4214d274fd79fae60ccb8d961931c13c069768bdb2e36699ca29cbc131c1616e4d496998e162534b4c97109eb74e4cc1d56a9a57a5aa2858cfeb2d4a4b0c9c990b09ea73facb5292c3295a42c28d1d2ed23455c76680971ca35f34048d757199a025c62964ccff235d576eaed8ceea9a353449645675988259d2befcc412fbd3e5e7cb8c16b4d73e5c60c52bb9f2e4aea96ed2dd182d5a9696e8c189fd74b7495d5491a9223faa95cd49125713fa6a488c149fc33f847f451a59fc246927ebcfd71fd1620ec4196a4b38b16bcce256bbad7669aabeed1f92fb96076753981c9eaf3d5c7a98f5b20aa1ce49f258bf814262fa783d2af1e0d69162039a44b1f718bc31698fab3ff67fc4d459b99d4266e2a00cea92801679631199e4a07357fc81c4fd19fa2616aad5c9832b5563562d786d10d721ad2740c86b1d01598e1d09662af035e044d45a8382b66a0a818c5ad206169a62789a68a40305449004fff9ffe26b2cbbd977135954ce4a49532a3430ac48d054a1a94226b2c99cea7326567be75099eea8f7101ca3d5a07b40e26b2a20c32b2881588e31a9622ae0b3aacb8256298f5258a279ac9ad080e071c15c915ab4c746ecd314e2185663882bacc7b32eb166b643399aca6bb06b49ae5a039c36680aca5c7373295522e39d948ab14b187cc52548f8e72523ab55c4b7247d4dde2778b4ca5cf2174b91584d862e6132b54d2c32d5142c6c1d9672ad535aa4b395061934a308487292c0a5db3f5c8d257f7934a30848729a38a727269460f91d53471538e30d8ea50b6615bcb1154cfa2ba0fbc85b4f0b833248ac91a84672de55b0e42e9a24acf36644b3c922ea28b4514b618f0b056a1e9c3d887b31236247c14a94cf134d40460478317134a101c03b938d2022538aa67d36f053a0a6cab08317299e522c0a8815526da60d48fc95f700e62694c0c84072ef1533e18b9a0f1ed247e47ae94cf303257dc039987b27265de2785cf0b0dc6247c48d97f721521aa2bfbc7b30f624dba785cf0b0f66098c3d88229045a1eb415a831701420be441c825f2fee558437192ed122a247448f90609e170a544d35061a6de2694d07858d20c267f49398fb5207e3c2cba3902128b246c491587051e095b0eb6194b525da451448a891d123e246c53787b30f6242c4973814d26ee3a34123937922c2596c98f5377a6ee0a544d390a92d560a4c19788f12ac23cd4418845b292a5b24c6a89a51cee514ab55d377029a0a544d39097215226ac149948310624a8422d96ab0e1639dcc348f011ec54b9e14a89a7223e4bdcb0689a4a1630a5485889a6ad875b0c15a87a70f5a246c48f891d122a451497692e7208a269436d859133fa49cc75090a914de57440a6904b1f8e434499399b3029a0a4c08d832f2ac220c481098d528b95b0e14a89a6a097412ca2c83a31e165b0c41891ad1ec541164d286db0b22411403c92731ed2)) (q (ReplayFast.packedGroup 6 0x118492885371fe1478627784fd1c825f5c8e6938d23c14e9e4d590cb274d662618b89ad05621afccc49add062e26b415891bd09fa13dc279993d05360a54ab089a733064d3ca9986d92ad623c474185930bbe1c64ca5931326163fd44ab89672242409a8dec6bf23fd66264d2807704d2101c8ac91ff09de13f47208e39271a6622813d02720a9660e14e904b1355643ec8789ad0c4e40bc4d4590fb21e540c4d4590f89f61afcc8789a9104a660c25b977b23795af6b5e89a6b21f268c1d1832f029a0e640c189a9104a643c2339280a37b26a425b8827135646f4bc08ef1267946f64d589a92e2212dc8de9734ac9746f47af5431a862592cb1b5a2d89de3ac4d1653119a464c449448d2ab1c7348c96a8d2b1a263a5a944d2c9251246ba7e7d16730823f3a858cb630aaa2d82760c8311d825deac61c077062e630ab81c18b2e055af681096bd1ec542ee5b18b6130ea1554bfc4fcfb1d25762b50d6492ca546ae67189a7238a46aa800cce3134e62348005ae385620ad48cc587d811e61f2c35c7b330d5475e66c8ce923ad3e968e291aaac2f1adcb0b58ff986e4c9461a4f859c5e38b47c251359d563ab489a55cd9c4a389c7c259b19352403ccd25001a38a5fead06d1e534194b9e97389acb1b34c74d435adf876e0ca4d3c5637ac6e537a7bfc7131efd3f1e98e93b8b2936b4cca48f8ca69759249815307ac924c1acebd8a133ad5f3ead28dcf2f9d405e35b86cf0cc249aac7cc4af334a1fd4c7c59a5895e1ea4a5b59319d5a3ad4c985adbb5ba6b6c854833b2e953b0673b86ff29996b6e4d49add0bd20cecd6d88311d82100c15899a5202e4d2c14a8fc735be4de4a2c8403067663648009145354e5a4c4d599b10e16573486498feb5bf6b7419d82b105360a744d489a5266a5b24d6f5adbb5b63e94b69861b0c4e5a1480c89a4b5b74d2c7d25addb5ba6b6c2778b4d25da13ec6a296f309e613dc27e89a9106217a48849ae31356583c385894d269e268c5e0959d1fae5a94b5099c1189636b414a94251f9e0a6c85d9561272642c430d9a4b3076445cc7189ab269e4c5c4b491bd277a4cf2c71cd231a26622ad6ed9a5135a4424d6d84ef09fa189c27984f7204650944d289610bd24d4ad6bc9ad12be597ad71dadb21520a6c14e904ab5b76b6c2f49ae335ae6b7423d89a935ae26b418b9adb134a186c2f49445127e4d2c4188ec1096e1afc88498e31d6665a43329ad531f2023c9a289a3207e01e41d1996101ad638ed6d89a535ae26b44b0861b0bd251144d49ae3269620c47608f630e0a598cc718705127e20c423294e30526667cc3458e3aac20a4cc3484672502638c9579352b1c7060c1cc5add934a26b44b0861b135621749a95347935a5a66cc898a8b33f3fe4a415ad7b5c611ecd6b53dfa67a46f2d6bc5e535b6269430d85e90d7e1accab089a935ae6b6c4d289ab2ee20c5cd7188311d82442405093df0526667ad6bc31735c66b6c4d2861b135220c476084b70bd20a4cd6b923f2d323b8c9a35699934a186c41884b7274a48fc04780e52ac2562cb4c93e6b5af0cbc2f49adb134a186c9a589a910621afc88489a334f20a7414d9ad7065e0ac4d6e98e331b63e6c8fb8235047e514407999ccb5af1794359569980f24262d6ec26301423e4ad71c295134d6b6ed6d9ae313525b24d6f908d35ba4ca498f5add93526b6cd6e88311d825b24d6f96992c1e268c35f89ab35ae253438582b1080e12dcb8991f72a2a4d5499e9ae1255e5674a7993512736669c8a888d70e9e4a047b987131f5a200c7bf9465265623b40379520b5c711ec4d686270bd21afc88494250bca4ad2d70c2b127016b7e4d5894d0e1620c425b914522595a66b4c89aab5bb0ac42f486bf2212509404d809f22724e542f292b4a37b26ac43091bcb5b70a544d35221843648829a9c5e711e211cc9f751bf8e0e2222ccfc079134a17a430d9345230219949e487070e263eb4ccf85e711e2234446b91bf12ce667414a8f3926a565a64d2861b32d16856cfe8f62b2d31994cb49a14b5b3170c87452fda5fa6adaa12c31728496b5e2de814d243142ee85d89a4b5ab26949e48f63268a12c4771923e9f8b2f6c7e25ad3934a25a49c55a2d9d6668b2d68d3dd21556b3e46a9156b59b189c4d6542584d2509285dc26921756ae66109ab913494a9608692a4aabb6384aae5acb8cca12f49a25ac9ac923462d63d823235d6b1641687810ebd523e27d948eb23b26a43d3991ca91f260ca475ac390ee36128d9d88d23653a5e66b8e96b573601cd5c4e3db00e4bf288ed0c3223a685285dc317134a60348fc9424af8f6064be34e97abb63a5ab3cc9ad296a46629d3c4fd299a64f49d359918f664662c54d02323f568c684a90e8a43348644d14fa586763e9275fc8c31ec548662bd9218adff0e8c4d6832f209639bcb7f4ec19d823afcd1855719d5a3ac475a9570ade7373c8548dcc9c6701ac06e80d89c8301acb3b8e5334d944a64d28e2522514c6639b9318a46b268c91a8e410136119c27e8e33135220c4b798e3f26da3daca4598a920da4dfc3718077332162a604d98a8a46b390491a809b013e62a64d691390362687a91ad56124696a768bc84ad0fca1f7291ac9a3246a38fc1d49a9d28b2390427e8f6d011e522c4d489ab10ba450c49c870b10624a8483691b1242e) (q (ReplayFast.packedGroup 6 0x1b6438598d112f225fc31395b329d60ad43d987b12d2e4dbcd4d93212b36520ca5a86bf20ca528c75c993b0ec561aea71986b052a269ca6b9a94aee74044bb98295134a4d2436d89612ac25ababb9c2932ee63d6cb0789a89eb726a45a692ed17823f5cb5297731356312c4d291d5183e3fac9608cd11fbe56cc80886272a1e63446a28dad062e023c8d08d13052a5a5c7c0956129d6246c6e68f5aa9d75c444d55773934a56cc8088317011e26a449f8295134e5dcca7194eb056a0ac4d6e9722a9d72694808977329c656cca7589a9052a269c04783170c4e25847c0956126c2245ca5a845d30d21b642c988f126a667f4c8f5361934a56cc80894eb130626a4bb983172ac25a5ca718295134e450c0478627299a4d82d6ed1430c4e12dca668831247e0394ac5807922f24d94811948335ba584a9b0dadd017a4d84ac5977f1ebd5dce80889a90c4e5dcc15a8831134626a449f89a512c2657cd3c94631d115dcead9901129d6260c4d1814d07465a5c4d1811b2ee553ae4d294eb27555a3e3138961127e6afc43486bd215245149bd95132d1e408c25793c1303e64c432796550b7e19329d5c9a9189626948ea8c1f169a4bb47f592c119a23f7c5e08fd72d4a4e4cc1d94d12b66268c0a69887074640444b08d950c4e348c49f950f357e36b46c392af10d20e649d583b1077a3a244d38ce3238a5a6c76f99d52992518480859d59a8a6754d718d132d2e5fec99083011a5660f496a8d3d1f065694a9b93cf1b9a5bcc8a2946b312d56e642299ca9f0f20847c3587d91aa4992808c9a92022583c14d829d2095675618b808f2f6e26946d08da32f9a510c1c5838d33aa1994c3e86e32b71622e66b9848a1bf0c84cbd4fab935a4e34b685011b0aa26a414995b320224234994931ea023558480895b3135a0a541588fab1346053414e8831135a437cc459138a1bf269436d861b2692269c4d5870b213a397c9c590df0eca1d8c46b88d133be67a4c88972b1d8a115c763884d107e1c6480b999d2146131cb255989a55e5672c45d65b13593eae14d829d209540464d695b3056240444d495b31f5636b46258bc11fc63fac5a68fd72d4a4b0c4d6829319a23f7c18b808f0562373c418988b09f656cc7d589ab0c365c4440c967eb117351414a97412ac2344c7ad5011934a09a48084f5b934e26acad98c4b1a465dc4d2580bd222e63147ad988a9f570c5c04789ad0562268c0a6832f074661b4d3c970d07620ef4a6d958b1f5601ccc3f810f263d56cead989a933ee66244d4893f321e268c41896671ff21c2cd6f89aaaccf66244d4893f096e56cc31398e52e7a3aa4d4455b3ab6626acc87998913525c44c7287b30f6252d49b796673227644ca4f50038efe1c3c7fa55b3ab666a6c18b998920060a6ccd19a9b228626a2cd1d4cd29c654544d45003ab664e944d455b3b21e6b7c4d1590f8526643c4d59989135212dcc729085296a6a7ac87d90f2b6667dc4d455b3b21e56cccc489a9062e0a544d3829b2a29682ea4196bcafaf1624c8f5515934a09a423286270d7e12dc49f883131ca54548a1995b09fa3d7cbeb856f3416453c801590fab662694cc4990f13520a544d3829b0c4e450cd448f67053a6462c87d5b3134a6624c8789a912f225fc4d199a304d20c5c1d1814d35ba189c35f84b7106263948a188f12c9e4a04233971332b6148427e86950d42533481198c50b1e3c242a785570ab215548778f62b21f643c4d4564f862e0e8c0a6818303020e64be8829d23dd643ecc495b3134a268c14a8077062e0e8c0a68627127e6394d71829b321e13f485484f3284a408c8b19a25328a6014b27828726563f247189280b21f662435f862723fd56cead989a8ad5f189c9da91930a7a4092ad9d989127e6394ad996af33126394ad9969912f225fc49f89611b5a37348ea8cd135ba3654c878d45167246947f58c4b1a460a544d38ce3238a450cc0884ef09e61a5435094cd169a408cb118f6929c61644acd83172e4640fc2b589a31782361c15a9263029a0e8c7f088f12a0e41c47ea996b2d4a17dc7d4919729da3f3c16b8fe91ca6344cbe68fa6ad5f26ac97390852969604649f84b70c4e1afc9d29713134605341d198ef26de4a043d9818332be69e2ad9c831331224fc25b89610d7e42a48a293a52ef656cc4d19989228a20c449f84b7065e58b4d3c55b39356217438597712b666044b5755bd8d7e12dc41897712b796626c2a89ad05626624b69861b2d4e26944f98077080e48940ec915ab3130a4c18b89ad33122694c06807704d2101c8f08ff1274a26a2cc4cff1062e26b41589989053655849d3829d209566267f893a513513fc64d682b11fe2312c6688b39234a3fac5e08fe12d4a4b0c7ef99891b2a643c18b89ad0562373c6a291d530161a8427784fd09ee13ccc9e829b169a0a54ab0829d134e36b4cc1911b2b364d3cd2594cd20961c646c2986116723f847f48b6316c2153c4789a28b0c3618403b8269211a101c9c68e41279a4732c05cdad135a0ac4ab0829530160a6c14e904ab01726ac6c2980b211a101c9c698dd03ca456a7f8c9a500ee09a42039a53244a07648ad580ba236269c8ea8c4b19a22ce48d28feb17823f84b5292c31fbe268ca179add1b2a643c6e78d450d7e6184c0388f10db263bc2ef996930165af481090252162) (ReplayFast.packedGroup 6 0x1c74478924cb5136b4c4d589ad053a0a6cbe359c58d4262949b25685829a268c4d482952022269c0ad815f011e2694d69956105264c7c7b396850f4e24fca7191432f323d7c22e83171f666a4cc34847933895a3e8f38fe6ad0b0e5c14d815f135626b4b42908aaa2b4b8ca9b907b1b2967e6ac28fc11b1250dab89cd89306556ce67189a7238a4b32c37ccd130dd67de96f95a523525b1483992e19b4a4b829efd3db1de33e0cad293b3a5be5b14d68d1a91b4a66a67f392e19f82479a859cd3921655c6e5ed971aa7db4fb497052a5a7da366aa9bd53725c160cea9b8d9ab3af34b469f52d59a564b52960cd2b1a7d3fae7f592c0a5774aec96052bda57a4b02961cfeb2585663e95d92c2a35337348d450c79b9a431a8f3cdcd23cd38ce6e791a8a923373c8634f579b9e479ad49c83910220be2ae3c983135958aeb1595c69eab3d54d4957e9a55e5fa2b7fd6ff13555866b0c89a2b107620c808582d9c3660b2c90ceab324162a6c5489acab871fccae155c5ab8a26b2ab1c6252ac549262069248b1873874c615003a006269ace5d9cb134d6696cd289a8b5536aa44d55a9fb53e26a27accf591ead50067539400aa8f13dcaa355fb8f5e57ea911d223134946d620691b4a9f753ec4d55a8383766a0a7f4cfe9292148060dd9200b2673a8cc9959ef8a1667bab11cea52c4546ce8d990009fd33f847f455c7ab8e38cc190998ea443064c122825901ea4882d64d2b3359165264d2896932915f1eb2d97c6a7eb4fd4ceb5453a8a66ae28d1d1a3306546fe99e91bf1ec56b6e85a92d2a7f720e417e99f2b1173344c455753a7ea4f52cb8c6b732e16b4e80889a935a626b431395a8b5a70a74d69975327f66b4c14e8269011e404414a89a735b61c74952931f202601c494999a911e24132cd4c321109666a405880d4a7f726a480893fb135a189cad453fb93526b4c4d196c92c1d62164d6896324bd6b4e14a9ad3134e2694c799010b5a740444d489a50c3656a4d6d829335a61b644d25ad3934a186c4b493bd35a6269ccee98850e1655849fd93f7109220f447488a135a2235c41793b2b3bb26944b49ad333b94fee4d2896935a64ef49fd59219d666482d68c9a50c366b42c37ccd73092345a9d6c8d124c94a960e292a4ac373a04d075a93b52626928d6c9a5183e47548d6556389e6558aa8cd5190a9a586a808d011275a0a6c14e9a72a75b26a49d6960f275a4044c3789a3338226ac4d484b70d7e639441896dd353e5e04bbd94b51de24f7a9d6c9a9275a67dc4d489a302364eb427795b3143a12dc35f90112e2667e29d6d5b3066261bc4d48317275a0a544d393a52a2a450ca7194cca75b4044ad98a1d135212dc35f89a33382046cb8999f8b0df56cc4d6832f30de583c4d4586f935a4044ad98345068661bc4d155bd934e492c5348ff4ab6756ccade960f135167d695c969ca68351641cc55b3a022028413189a302ba0a7414d9844ab7b56f4808815d2b6609749a055b3a02256cc4d495bd02ba67d44d183a334f2060c744834d30fd48661cd83b1073156f635f90112b6656f4ce086a3243156f680895bd014226a49d29369134556f680886bf2b6656f4ce086a3243156f64d295b32ac20a5414989a713525dc49d284b710621c2c8fb89a32f0223c477894e72b7a6b7c437975eab674044ad993ad02ba09749a055b3a02256cc2778317053667044d18295134e5a3c4d49a892a2956ce80893ad04ba05749a09011275a02844d493a526d2268aa49d4590746524a9d6d3ad1351551e2da9546a75b4eb480889a52b66098c14d829d322956ce14a89a72d1e6a26a7193a5228653329d6d01102ba26ac4d183a3014269e414d829d13464eb4c22568fa0225b644d55887b2ea5d1a924c26b24913eb6389877f1f5940464d49011310e5a3c14a89a722866a2485095feb5134044c43968f0d7a189cd1d5061a5764182b47c9a9052a269c80898872d1e24ec38591430c4e20c47fc9a88ad1f5a3cad989ab0536268c0a6947732c9621ead99011310e5a3c03b8269011e69b407289a92b1e269c8a190a12dc720c4a6696aab10f4044c4389a90e165b8c15a8fecadc756ccb4796e3011e01dc1349a6d017a5d02b71ce5d2d1d621e4d189ab074656cc0a698872d1e26a4b71984d053a666c1598fb323de4cbc72c839902fe61faccdc26900ee023cccd9a6d13460534c4397411cfa0c0405c80b524b64e1ab71d68f2b6640444c18627205e5b8cd47568fad1e26a2c6fccd1134e338c8e298dead1f40444d2968f30d6673ab47d9cf33ea56cc808968f13065dcc0ad815f1f665a5c05e996aaee7673c14a89a72ee626ac808968f2ac256cc1499a0927e6654cb4c9adf011e0c5c4d2862712c2538ccc882b5296a3e0422e98692792467acc8c9a722862694a718961127e1af43139213332212bcc9894b708ca20c4a668f2f247d664644e9143134a258449f86bd0c4e408c9b2845d212a4f0c8c096df32de49c2b4cd011339e1af44d2862721524d0ab47c293062e56cc04799cf052a26944d3901132461af4bb986272d1e2584a71969923f66644d7194830b6a544c22e8ebb112a227444d888f327a585c35890631fea1b743c0918120aa49b4a15880930ed5a3ece78295134e40444d288312ac25a3ace7c293135240444d2977313460534ce789ab2a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269cc5b8d2314a21b7c37186ab255a13f46a299b52ff261649688f8325be46a468995f320e56416c8296489d9b3b344c189790d321a0c34a8c4b134e23c44d389a913562694b648ce318162ce4b988c13234a4b74a0f933121ca308461486df169a42c4bb0969d311a44d4a108bd31fca4c0466c8ce930464b246a292c3258a56ccc5b8d8714a21b846d691ab08be565c73d85952f7a103c6ca95191f72474cb428d131a2d46ae4d389a913562694b648ce318162ce4b988c13234a4b74a0f933121ca308461486df169a42c4bb0969d311a44d4a108bd31fca4c0466c8ce930464b2496192c52b6662dc2398d870da21b846d689a3178246ac68c8edd23a61e9c4af94cf249e5a146ca8329081e501c1b397bc9dbb34644d589a52d923abc7568d8714a2348c98892d51a4e67e46ca840f2f7a16542f88ec71db93b3636f89a513523b3434b8685014258344d1845f1cf61554a9d4ecd934e23c47664fb99a464c4496a8ef0a49f6274a8c97371f3e20ac9274ecd9896269c6718c0b16725cc460991a525ba507c99889a521ca308461486df169a42c4bb0969d311a44d4a108bd31fca4c0466c8ce930464b2496192c52b6662dc2398f6d1d563ab44d586d114a21b843718dad13520c5c03b997b2d92488c8b185952b2e17c44d18bc11d96183476683a323563ee419491b72bde45744978935280e65644dc835d225220ac1cc81af02ae530c3f692a69f7334646c389ab134e36547dc8d2326224b54693965325b65b1497191a920e6479c7e08da5286e368cb0a8d89112250b4ac295bd1a89493e3c6883d249d65ee72f840722c5661603b9a45330a229aaf7c6df0dc657bc90282b5062e01dcbde997b22b204a48fc99b52a2e69b2b19c0a1134a0c5c03b96330b2a52bc2f553dd8c7218ec8a19a0eb3bf0a4cc8ac8312ac2692ad4ac8f1205a6a52bd3c8f10b264162c7cd31d357d59a612f81ab081e0c5cb3496e900ee3ecc7249159224e083c09491ccb2935d94a6f59f99f065694b6292e31de246a46d08da31fce0e3446591e72a1667e2a4bd1d32d094acecd491d3314966a669198e326063e0ccc999a89cab42c472a56e984be0284cda590593560e84abd9875320a5ba285dcb4d1672664cac293032c9242ec9594fef8b123fbacdbd021336e3d8ac1fd00f307d4a966c28d89254a67148d48fe7292e479a970cfe7254a4b82cd7d96b335d67d64d19663023621cc8fe846720e94e8e38588db322d51e659c94792ff955264c184fb2a9241b49d1540daf0e52a4a0654e590ba5392d50cc0b16725cc46098c2935423ac475992a933e96a866059731182630a45e992b7304a6a84ca459f5a32e67d2ca4cfd11caa5a72a06d7872cea5034c1297fcaf3326948728c2118162ce498096c128f34fc495c9aa11d66465ad68cd8b254a446c9f69ad09de73bcc32f52fda0fa3ed2c41d13734c20e62acad59531064bf4a3c8fe89f4b338c7d289a6b38b446ca9b54e3a32e4ae2cb5c7193533408cb86c8f120e161b6b9b9519105a1492c41dab72b2949362c988f108f61b9c82c595f92c623c438e8593204622ca824c9a50b2623c48244e199c32386c98f5513b0ea5d4293cc47324f141268339048b14b4b4cac28f833351565660f8c29134a59ec9f498ccae634694b9850d990ba4362b2fc9ad12c6597aa56da6b29593e3668998deaea7269c4259752a1b324fc3108961357d548e6718cd12d36622ca91526f862e5edabe3d1d731154016d62907caa47335cc7193111de157ceaf991e6b3ef334469189a73116335c964939926224b54cfb55518f4655427bacf752a4555464b49550abe73f0480095f2af736924bdc5ad3a2ba56eac42d6c5223662129e8d88d19ae638c6748f8330464b7c98893d0aaa31c7442099eaa593471496458b7a38a3b7ac42d2df31096a26d448295134d6a26d44901113521e8cc5b955135a65b244d558b7935a260c8cc5551b51240444d49ad313560cbc4d2955105360a7417a908aaaa355443d1893f316e4012cfbd2db33ed5a1696998c91de1468e69391352fdd52067eb948123455f3e96893db1f065f3ac42ce331b4a62147f3590385364e34c8153f5a5c66b42cd4cd8927da60cca1b91a933516a26d449ad313560a7414d9964b5130a5480889a512d2186cd4489a710961b6cab088f127e94f4671995a527a23f9ac42cfc11ead6a26d6989ab3512269480889a9310a0a4c1978295134e25a430d95612d0a268c4789a791d125324be387a7127e20c493790c121b21fa47c657c7b5a626ac4d49a89134a4044c42829b053a5f1ab42c29d05366a244d290111352621430d96852b2a42a4c52902334e6544a9e8d3d11ead5a16d699011135226acd4489a5310a0a7414d97c6b51340444d49ad313560a544d3871d134a023c4b4861b2ac26a244d196850f4e24fc36c995f33ba23c4d3c924d0642620ab42dad313566a244d183a32d0a26b4197986d243269e41de989905620becb8694db2bfa6a64cb55a89aac226a4d6989ab2d0a0a544d3808f202226944b4861b0d7a6a2449f897f12f2450ca7199c5062e5e64756857527166524c7c869522125e9abccc2930f4e24fcbcc89a50c3625a4caf94e3134e450cab09021322a20f43f187ef334a3d7c22e93c311aa677c9ee8f5527ee26e4a15846d1d7d64564d390212ac2) (ReplayFast.packedGroup 6 0x3b22731cd87134e23c46ca8ecd1672469460592dd2e62507c9618c1326624b14ad98c21185226948728dad1352338c5e98d231cc6260c4bf89791a8a5bdc4d18bbf23e21b0c2d7963923d64adc88b97fd2d3a6234c5b956725a24f6c7789519329e430a731c9a711e23b344d289a932f6398c4d189a922c625644d28d231b0e26ac6ca8ecd1672469460592dd2e62507c9618c1326624b14ad98c21185243946d689a719c62f4cb06811b0746312cab5967b0b5e16f42dc85bb311a62dc5e094b5256e5d6c49a829319a2622c418914331c6335c988936f299a4b6c25691792afe14cca8c8b4d2d415bde4c18d451a46361c4d58d951672469460592dd2e62507c9618c1326624b14ad98c21185226948728dad134e26a4671960d189659ecc4698b72ace4b54b7b89a7135226ac1d1811b11e268945a6847b09de5744a45883122863d7c256917922ee14cc29e957f0a5216f43a89366b44b269c4d48ce318162ce4b988c13234a4b74a0f9331184230a44d290e52c1a312cb3d988d25864b14ad998b712f225fc4c18d8711e236545e99a2517821b0c2d796392e8a430ca8c84b3326d5bde668988b19ae4c44cfc8d271a26345a97fd3111a2e349ccfc5a259a46338c6058b392e62304c8d292dd283e4cc46108c29134a4394b3d988d25864b14ad989a7316e559c96a8d451b0e26ac6ca8dad13522f4c95b9799224e33648eb8d27262267e2731c9a50d8616bc3589633835658cab50d3b32f325a82766c9a713523b347319a24a25324e4a4588310e16517c7fc8f9f262e2344cd6907508c25782731c9a50362294437086df0dc601dc158840724466ac4731912925fe5bdc0eb98dca25326942038077244616540d8912905620c5c8a294f511e242a4d2297172c6a5de4d1388ad330a3db4a5e950d122612cc35593152261689676689a92b522694d12840f2f7a46dcc3cc31706ea0a74c3c5a259d9a26a4cbb86df169a1b443708d952b52348cd1289790d32312cd1b8d2319c6302c59c97311826469496e941f2662308461489a521ca59ecc4692c3258a56cc4d398b72ace4b5488d8d451b5a26a45e990b128423f949808cd930924c44ad28f8b27ea5b546899421134e23c45e98d171a4e5614cc9984123863f3c98190a30f223e9493288db1781689676689a92b52446c4d388f11b2a2694cbb8d4512721b7c5a68a511672469460592dd2e62507c9618c1326624b14ad98c21185243946d68ce3344a4814c9997bd056a1654b43984b344e42448cb97612d3a6234cfb87b310e621d443b961105264322cfbcd85052667dad1bcce318162ce4b988c13234a4b74a0f9331184230a44d290e52cf6623496192c52b66269cc5b956725aa23c46a289a9127236b46899a373116475ca4588310e16450cb608ff92ec23d7c5b18b61335a163c2a794bcb46f446c4d388f11b2a2f4c68b8d2733ae56947c593f52daa5614cc9942d30825d94bfc911723863f3c98194df346e61d4d1395571f4a1da483b8bc09d9b2ce44d48ecd2be6260c4bc86992bde26ac6718c0b2e62304c8d292dd283e4cc46108c29134a4394625967b311a4b0c96295b3134e62dc6a28d870dbe36b45e996c92ace103cbde91b71a2667ec6c38ce318165cc460991a525ba507c9988c2118522694872967b311a4b0c96295b3134e62dc8e992d31f061e9c09489ab065241ec36f8b4d0da21b845e9836712be533c9099407125e268c5df939d23e24adc9808cd919d2608c68b98c92b4a54dc8d48fe723ce3f046d298331b125614c829304b3f72694b64831720f6312c5a6974533f60a74c3c5905b20a3e92af7c9a90dc21b444d58ecd2be625e434186952bde36546718c0b16725cc460991a525ba507c9988c21185226948728699189659ecc4692c3258a56cc4d398b7130635146c386df169a36b45e996c92e8a474c3d394f51d021c742f08be72ace5a1472889a9134e449c5e0846532b65004d074e51977e4adc68993012f8f5f1c68b55679a264002893cc0b16725cc46098c2118522694872967b17a64adcbcc8cd93092344c68b57459a8a36b46718c0b1a46548c689900125aa3bc49ed92c1285a5d94bfc8d2729be61d468b8fe52602475aaf7d0c32a325cdc259882b0a4d57ce76689ab0dc62ce48d28c0b25ba5cc4a0f92c318264cc496295b3184230a44d289a900ee65ecb64922322c657cc8db95ef22ba257c37189a500ee488c8db89ab134e5b2418b8d870dbe4394ba289ab0652575c36189a30236501c91a837d22760d8c89395671ca256baba2d74501420a74b34574599c6269c625967b311a62dc69191b7065241ec18b8a510dbe1b8c6d686ab255a13f46a29745336a5fe468992d120023e0c9ed95a52a6e46a483991e71f823694b62983333f636241b998792b0a38d469383991a2e0e84c4555f38dc626a44d2997b00ee488c2ca89a713560c5c7668d8714a21b7c47895f30d2e1a140d580a12c1a5f6cb749169295e268c7b985f10bf23d8c2599660abe7269c37189a9134a65ec911859529ea348c6ca96c90dbe2d3459c91a518164b74b98941f2586304c99892c52b66308461490e51b5a338c5e98c4b2cf66234c5b95f32bae1b0c4d18bc102364adc91a97992ff2616466c92d130924c4496d92df235241cc8f38fc11b4a5b147e18d271a26345aaf9cce3311a)) (q (ReplayFast.packedGroup 6 0x33444d391c519c62ce48d28c0b25ba5cc4a0f92c3258e4b34625983b2d363b7c6098bd317824adcaca98e31b0e335cc45931125b62d344d58d231cc618c436c8dad135255ac4c1897f12f23514ad288f10b264f4c7da9ac91f9e365483d953723523f9c8f38fc11b4a60cc6c495851a4e344c68b5ac99b0e26ac6918b391de267e46d08da3313a616469388c7220e4ffcd6458d992726362867cd95219e6b0c7785595969a6334aca8b6316c255ec2a798249cc7269c4d493dd1cc5483e424920ea86f683c38b9400a607348c68b8d271b2a361c4d5965326065b1497191a920e6479c7e08da5286e36846d18d89071a232ca8590b29cc7398c98389a52d9221744d54e639cc6268c4d386c3260e26a4a45883108ca44148114e63a60e21744d389a9260e26ac1d18e63291620c495a4e63852626ac6c38e6318162ce4b988c13234a4b74a0f93311842269487289a92c1a62dc83d8d132acd62de4d482931062269ca4589ab0746046c6c38e6319c6302c59c97311826469496e941f2662308461489a521ca5834625967b311a4b0c96295b3316e4c1c6ca96f711e221ac4349023231655aca5a94cd095a36846d185bd2afe223446588c9253a5fc2956c9ab06be685ca0357f1b0ba3d8a731d30710ba398ac3cc939291620c43859a0f296a12b48964e63934e26a498389ab0746522c4188e63256a2694b04840f30f25ef2731c9a7135220c4a459307255e21ac4349023296a533425691791cc64c1c4358869299a0a4c4d2960d1356361c6688ce318162ce4b988c13234a4b74a0f9331184230a44d290e5189659ecc4692c3258a56cc4d398b731c6335cc45931125b6348c6ca86df169a1b4452886e11b5a26a45e997f11a8a260c95696b7330e1b245e0883b256e5cdcb5057f199c62ce4b988c13185259ecc468cd119ae622c98891a525ba507c96192c52b66269cc5b98e31a463654a9199f91b42368c69388cb119234648cb97f0a56b1e9c957886b10d2408ca6684ad22f21fa49294e6393560e8c3f49252afe35fc4b244ecda2ba3fe2983c9a713524c1c76689a305264e8a766c9a91d9a398c98392b5127245144d289a72c1a0a4ca4588310e164c647fc931726de66b4ab595e112fe25e423991290c12402a95ac9a5134e449e18b82b100ee101c1678fa92cee24e48a282932ac220c438594012f8239dc7fc945f341e2014cd68f62b5a34dbcd4a53079cc62694b6489aab2ef510415e9609263d398e4d48e63127265dc3d392130e161f9ca2f59779352269c7668e6332ee351449c8b39234a302c96e9731283e4b0c6099331258a56cc6108c29134a43946718d23052633449d191c510621c2cb4d89a31a263b7cbfd8ff92c1a4b54625967b3116335c98895a51f16302c59c97311826308461489a521ca312cb3d988b1a2e349c5e989a713524e8c5e092b71346522c6d6914326de3d7cd4a99ad2ba211cc88b8b4d2b0a5e649839ad09cc7398c76689a71352449c4d18bbf0d864ad4149883108ca4414a2dc465324620c4a4587a70b5e23c44af91eb2286646cb1c92131ebe25fc497858f201a17cca2d90810b9241f47989055107a58747b152b599c6302c59c97311826469496e941f266226948728c2118522f4c95b91f12ffa5a74c4692c3258a56cc4d398b7135216bc36192b51356361c6d6829319a2622c418846519ae441498889a719c66234c4592c9291633444d28077062e16bc8f8907b1816450cd4a9549295e351462595a52602344cb248d17260a4aca893ce63134e26a44d291270526523c3d389ab07465824194831700ee257cbce9213299e0e648859407053a0a6c8f18e7928460dec1b2914f2fba47e4cbf82f904fa1fec73f92e8af3b26ac194895f06be533ca03518b9b5a462ca915127934a398c4d48d131356583483d8d871d9a43946058b392e62304c8d292dd283e4cc461082932acf312c6d68b3923165cc46098c292cf640048d292dd283e4b0c96295b3216a348c96a8ce3311a622c6688cd726224b6c68b8d27134e2f4cad299a92a6e59248d496c11fce479c7e08da530663624ac28d331a6a50b4402880b304a5ff495b8bc10b5e534a8c5ce5d1a89398e7668b39234a302c96e9731283e4b0c6099331258a56cc6108c29134a43946d689a71352338c5e98d9511e2398ccbb911b2b523514691918b1352398cad48d2332ee351488d8939134e365459c91a518164b74b98941f2586304c99892c52b66308461489a521ca36b4671960d189659ecc4698b72ace4b541498cd12746622c8e2948b10621c2c8a18cd717824c44ad28f8b27ea5b548938b4d2ba23fe47af512797a62ce495b8d4519c6449cbcc8d131a4e5e728c5c9a3177e462c8f886c30b5e4e8c8f592b72ffa4ad488b969d2536559c9ed988d316e511c68992d52b4a397c7c593f52daa56146938d1723ae5b04b198c4aaf3b5e74cd54e639352269c7318f271352398c3d3895f134e23c4b8494f50b12458c4bf9213125e492c5a6965d1a8a3a048e98d871b2a3b3459c91a518164b74b98941f2586304c99892c52b66308461489a521ca36b4671960d189659ecc4698b72ace450cb0d94cd2c5245e486d87ef1782435c893847321865a12793c9a30d8620c48a18465220a586a925c9a70e3a23c423d84ef1096658c9258f2722f63d048a88f6334b2) (q (ReplayFast.packedGroup 6 0x26a4a2d829320a636146d691c51672469460592dd2e62507c9618cd1258e338c9668c1326625a6c76f8c2118524e8c4d18d95223639746a29a1527a16a866058bd316723f448589aa0b42b4394b3d960d1895615e36c937508f223c49e9859331ee615c3898719112e55f4a0dd41b3429615e36c937508f223c4c2b98f6a73f3e24c0f5123a55e577c03b89ad080e1b649ba910911e24f4c2c98317348a448c9cf930b2fd2259c4ab9a7b2f5a22d494f9a58b0af427438c8e5f2afa615aa2dc9ab1cc663664d693792941414e4d6840703620fbc158915a9cc726a44d38e630db20a4ca4590530f4e5dd4c6c945b12724c6498e936f341e549ccd6858d12fe3ed495089390f4e20c4af086092251516e4d3977524b21b644d59aa726de683c2c68fb528b6269cbba89ab354e4dbc36c9a0f0b1a3ed492c948b0c62697ccbb90ab1e325944bba936f0f4e1b64c97983512fe25e4ae1945ea8b7268cbe196510bfa1e9cc97983eb1b3269c731905313525dd4a4598d928b56246bc398912ce9516e4d382931cc6414c4d497750c621b64a2d89a71cc6414c95a89a8a8b7268ca45902328b54ad64d583a32eea496419489630f4e20c4a458631256a50dca67858d280e23c487e5259a91665acb0d5053934e26a482982b1228a0a4c418948b1cc618c418b925903720284ab094730b5e16f43528e8513465c9449c870b1cca627c19d840304ce0f947fc945f07d20fb498e936f310624b49a682df1f5251a2a39c9a705620284ab081b9228a20c4a4586310db251cc49c93a30e16268cb068155313e6864b9282670676100c1f28ff9225a500ca2f83e907da4c747c8990b310654fc1cc82df263e4a0c1b79200a8e7269c18b80a103724514418948b0c621b644d596512d925a4ca398e5f11e242a49e984ad303e506c7898f6312163fca92cc9a71352414c1589145052620c473192590b7a3a1449c870b2542399419d84032b3216e4d5394ccab3356644bf89192ac24de4b4983e51ff2517c9dc83ed26de23449a0934d075e0ecc7ba5599a5421c2c49c85af134616f48a28831291618c436c956d22965584acc92011cae3fe48d8931d217a6afa92cc6310db2496436c86312ad62464489897912fe64bc4d39145106242a4bb7948d0e16449cd6481512b316b26ab095992402395c2ca9ac8a91b451441889ab07de0cbc08d83a3248e52349bc9416a4b3268c85490da9ccb18c436c89a7354625842c990a9354e543cd2299fd293a4dbc34484ad2ef53a162d789a313565ac4d5383ef065e5b241d1829b26de45ac14e93791ece3a14b499a7d337e1004732925925de5592d64d1b132aa49caaccc2b126f25664c6e5053934e398c82989a313520a4cd6486c31062119488297c30b5e522c31886d90b26450cc5490231f6a4f8c353960b0b921c1483a54738c621b6447893752a0e408ca578f12b593398c36c9053134616bc36189a713520a4cd40883108ca441431897c3291643cc18b88f10b264dd49e9914320463ed488493e32a02172483a87051ec6153cca75053a0a66b244d38e630c6226a4a3985b90d4a64ccc3c5473934e26a482994731d4a3a9cc3c5473934e26a473182933592414cb06947333be4a84a45931d0db218c4d0c83170e1624e447889610b26543c8d0950729e6506c7da99fd12fe4a1488a944ea8e71c2c9d18939046e0554418948b0db2046c47883a328e647f4ab08ff908ce4c74cd999d12f1652d4be05a1991e24522829c9a7135226ac1d19ac902aa0a6c050811b046e0a4c418948b1cc6414c2d785b90d461a943459a19300247f4a5a9a1308ce12cc2569a0f335e520c37f8e19065261a473b9847232a0e648868f0500720ebc87d5053934e26a4d64960d13560e8c0aa829b11e2046c11b82931062522c73186310db2414c70c832907320c5ca83837306e20db4c169594a0a751cc78990530b264f4c81184bd2ac23d8c8109093236156567d982ceb593269c4d4948b1cc66b24aca9759217616e49b794b52906499a85dc9a71cc6577cacadac9134e522c7318631135256542dc94b52ba54a864bc92a0ab2b0a4c6688ce31672469460592dd2e62507c625983b2d36304c5e989a713526b249d18bc1256e5654c458cd72622471496192c7259a3b7cc7188312916398c31886d91b5a55ac4c1897f12f23514ad28f8b21764a9438588f112c2164cae9885d26ea450c3d9961110f221dc45987690eda1d9285dcd4505262ce4605973118262f4c5e092b72b2a622c4d48d131a462f4c68b8d27217656147e78be6b593269c73189a935925d649d9914326dd4eced6489a72bbe398ad64c9a7135220c4a458e630c621b64d6486c30b5e119488285932286408c7da85cb27c56b264d583a31352046c6c389a7052647146718b39234a302c96e9731283e4b0c66892c7259a312cc1d969b1dbe522c73186311b5a304c5e98bc1256e5654c458cd731c64c44d6485b911e252d49d9907b065245ac90d8d4513064ab290dc9ab074645ac6c388311de2486cc1b9143280e5324766936ea767269c149948b135216e4a5a85bd19a247146718b39234a302c96e9731283e4b0c96392cd189660ecb4d8edf31c6335cc45931125b62d3469188311cc618c436c8dad1b2a164c8a1936f299a12b4c0f957f30ba430c9d9918b2ca660bcb245ac98526) (ReplayFast.packedGroup 6 0x3ecc7b3928b30a2562c9b78f91221255fc9b9854f0aaa155c2ac8f5f21ba588c8768f0d1ec55a4e68991231356685414a8831023625e44bf96931b42368ca8c98b9119655fc29284b32bae430c810819908e64942b49da15183e544cc1d9123238a338c59c91a5181662246688fdf259a42d441889831a8a36b44bc897f169a36546c3969323a657748b395232cf6538c6148bc1182611948319107290157de4d28c212fee09a403b96a33232453cc1d91f91f663d9c94598512bee5f749b898df2b164dbc7c891092f9a5d9c7b096852afe4dcc7b98d170a9e15548118f5f1ec6622c9f58bc129c55a4e89189831a8a36b4a459692a2ff20c44d58919123624244899a5f2d625b24478956122fe56dca0189a52feb5fd47b159478142651ac5cc46708ca1184c5c922cad27448c8e28ce316724694605988919a23f7c96690b5342a307ca89983b31be4b4c6ca8d871de24f6c8248d22b0d361a441889a8b0d3448c4d1846513525584c349a152d2653ec8e28cd116724694605988925ba2efc7f0941f258e312cc1d94d1052a338cb4d8edf22861b0ccad9365130635146d68a5912f225fc5a68f1509ee533481193eb232e3fa466b988b1a264bfc89186c308ca656c8a1961a9e2b448c4d1846530d2418c8e28cd116724694605988925ba2efc7f0941f258e312cc1d94d119c65a6c76f8b4d1b2a361c29286b32a323c548e18d1331be5a149698d171de2622c9ed94e31fd2348c6109197220e257c7cf8671118a5e62a7dc9a322861b0c232995b26ca29644bc897f2152246448985231f225584d18937928ae26ac19783ef2d920ac4c6e8e210226056ca7d97911da248e4a648595115e231cc8693e4ad275a4c41889a8b463268c2329a30ad2726acd0a897912fe268c23286a70d861494a8c85231f225584891906301420a545df8317053626a46899143095a5a4c8dc95cb22e546e689191c519a22ce48d28c0b31124b747f0941f258e338c96690b51826260c6a28dad12f225fc5a68d951b0e307cb3a8c2931be46e4691952325aa3bc49ed95dd22ce5a7488392b8a373269492c9122ad27098c050815d065e06e4158969328a248648dc98dd080208ec7b497d91ebe3e4c8849546aa272d3459c91a518164b74a0f9a392a265204c7f97e09c5f38bc3009742a9532ce47f090f317813fa66058bbf1fc2304c4d18fe91fb252a29e8cd2327a25f3cc66d5dd2cf552a6b3d94a918166334b3d92a928615d469d88f62a6d302849b455cd9a4e5734bf75513a34a302c96e941f3472544ca404e559cf26842b3acc0b169a3f5c6098c1f1852269459c91a525ba507cbc396751caa4ae2731cda11b4645f4be6838901d6398aa71cc0b169a3f5c6098c291672538cb3d97df1ee65d44c3a92b8a9c73f5c6098b39185259ecbef98ff29c5448e14a89a6b0af269431889a50db23c4ac44d2dd2585482641884b30a8255faaebd5d70d8648aa82bc96122ba685c82b9208a0d73a9431a906aaf3324bc7bd5a119356268c08d9a10a59326ac19789a335525ac473c83a302360fbc0dc8155046e6842d0ac29528b56b3e83e9acf1371414e37086d123855e4e49797929cc703b44db4fb1a22e3f3c7d855ddabba26a29d7cc0b285a5d94aee93aea5ff638c97f59f99b0e26ac6ca99f913515776c7f95dd2a154bfe6ca8d231b0e4bfc4d558859b2a6212a2dc9a728b6398c8299a1530aa63cad0ac9a70526471459c91a518164b74b98941f258633449638ce3259a304c998969b1dbe30846148e63134a26a482991d317a6516c9d18bc1256e268c9df9a15169a622cb0692c918964b4cbcc96491a3263244d681b123a60ac4b688d851a264b6c9828fc33111692e68998dea0a7398cc2a9052b00b334467189a7238a4f446d088bd1b45414e4d3905311e2516c4d49805266e63ec14988310e72692c27d85931cc61b64385948b135a0ac418b9857135a0ac4478933731f606c42038fff26fa59dcd2292af224668a42dc97ecb0af615c957832f2ebe4fbc6c295451cbe259ca0685b926de3e24afd981f00f25f2cd145857935a0ac4478933731f620c439c9a4b0b261b64385948b213a615cc7b8e5f0b724dbc38993ef33fa49cc7c484ad1ec651543b492ab10da44b2a06c9a70526471459c91a518164b74b98941f258633449638ce3259a26a4a2d93a313462f4c5e092b720a6304c60f8c29281a5a6c76f9805345e164c88d8d951cc636b436c8d232bbe3ed45a68fcf28f24b44b4e988b19ae4c4496d92df1c663f9c7ab8fc11b4a5b147e18d271a26345ac02c9a70526471459c91a518164b74b98941f258633449638ce3259a26a4a2d93a313462f4c5e092b720a6304cc028c1f18525034b4d8edf1cc626b46a2911b11e236546d68d2310626a84957832f06860d14baf8d8527a2558414e937934965f74aa28d132d3a637cbfe99492f9d6a864d38293238a2ce48d28c0b25ba5cc4a0f92c319a24b1c67192cd1352516c9d189a317a62f0495b90531826601460f8c29281a5a6c76f8e63135a0ac46a28593223623c46ca8dad0db24274c2b98f71cbe16e4389871931b2447cc7d8d851f4267f49e88b4d259e6a84abd8fd0b00b398c4d682b1052606c47ff908d21120d0c1f68407056247e4b3b831700ee0be473f98052d72469c14350539cc661544d38e63134a)))) (q (q (ReplayFast.packedGroup 6 0x450cbac90b902360e8c904909b10d6683a84dd12327ba26b484d89ab12c25d6485c811b228620c431886db09de685485b92fb1e964dbcb94976f1ebe4cb486e85912452119c7868f3f20ea3cc43e79750a1375d648a188310c62425c23294d726ca426cc9190231ebe151c2a290dd27d6562285cc831135a425c4d1978308ca535c84d992311aa408c85c9464ac4352944d69a150c624f7436d84ef224626acb1092af143a0cc419991f92ac2525408d814d328e43444d4883122865d648fd920926de25e498f97292ede4a2c7af932d1f2243742c8922908ce4ec47868f3f336d4346d0a9495029a26ac08d91232c42558450e92af294a26b431893dd0db613bc4d491432eb247ec904936f12f25ca48688f5f2e8e43742c88f3f2451651e8fc86db29ae651c9b49715135216cc8a197591ebd651ea6b814d062e558431886db21a20a74ca386c308ca1b6c277949b2e2a6a4cd6c5495a2465884ab092af294a26b431893dd09de268c23286c329ae26a441891432eb25254bc79365318a3d7ab10c3171b5a4f74d0a84ef294a26b46ca9123238a33446c389ab16724694605988925ba588408d88f1052a0a6cd3c814d0746338cab0829d328e312ca548fdf1826507c966983b2d363b7cc43826900ee5a8c99f914f1cba47e44d48d132a72628c6a288312412637c7c8944320be4ec4abf98150a6a5fe4b7c92d31a464f7ac43cc4b029a26ac1d1956111e2046c4d686310db613bc4b08d951b0e307c614988713526a149048e891a8a532473b90c33142548cb3d98ff31cd5886a5289ad0c624f74277912313461b0ca6b89a91062450cbac96212f1e408c9b28f5f2ac26312c50d8a12ea5621ea6b971521a2170cc4389a8b18b4fac9f35707865e5c1aa52c9ab294a6312c0ac03d302963169bc94a0a94b26aca5293dd342a448c27789ab07de0cbcb6489a9318a05341d198d722fe5ac4d54937929364c9c72a58c5906218c436d84ef13461b0ca6b96212f1e4344ab093e6a94b5b244d251cd84d201dcc6193cd23994f764d593dd135a4de4a5053dda24626a49ee94a5342a448c4d49143318a61a44359a0eb0d36854c3489a9294a26acc628e492d46630c7d98077062e62fc134916332f665149119a15294a049cc1089a32c1a312c5e08c2129c62ce48d28c0b25ba3f84a0f983b19a2335caed96611a2662247ef94d1216a638c18b98bf285e09a44d49869169a361c6d6829531164c4496d93032c924c04b818fd89c935294c1089a32c1a448c4d4914330d261eac62c9ab2d463d9c98f5661a24626a48a1961b342a52944d596a31ece4c7ac5fd4a52d9226aac10da1508ca26a4361995b224626aca5296a304d2450cc349821317e598489189a922861194361995b2c35598618b807731863eccb3084fd09ee6314836902332f63924911812723995986b5198c31f661194361995b2cc264b47c898dcb23741b4c8d58bf88ca1b0ccad91430c6262a4c5f873b2a8e4424a1258218d865a8c85496611f220a7498f90133041582e41894592cc642548ab87052c1552964d494a5342a268c4d2863130d22584bda9163255e26acd3c8e89224647146688b39234a302cc448c1f2a264b1c14a8ce3259a2f04b3a969b1dbe053492c91431b2a0a6c14e99471896538cc3d8631228625848b1886b299a268c0a6829d13560a6cca3956d29920e8c95795611cee36b408d8317052a20c46c38e9f0f6612b4c0f917920ae481cabf90c300f2501c49a892f2a4639e46a2998b05ee4154ac58f4701d25b3491657b5b42a61a44d491232286269492c94a51356268c1d18831062e05341979a5f2d620ac490f95611cee5ed4964863130f55ed64d589a307464514854863112c212b4c0f91792f6a494c7fc880512165fd2bdac0791356268c08d83ef248e39e4854863112c20b5c16a8fa907aa5ed4d088f632296232432888a8a94b68544d28631224626a48a1883130d21194361910526ca62fca5290e9029a611485498d721e96116c548ea11eca605c14d9844a1d3448c4d49a15134a61a4361883108ca44144d590e92286269431886c31062119488298bf26ca0c5c4b0832f21520ac4ab0978d2cc243d499c8e7b346244bca0a94511f224864a2b823b08020e64c6e97d9215e5e42874d48b315149664d2912313525dd492c5a3193461b0c2328523346243a49b2858b211e3b3c9365869a24626a48a189ab342a61a414a8ce30536260c6a28dad1b2a47146688d8716724694605988925ba45fc68995f709fa670427994cd18963da47ef92cd216a4384d0a91231352450cafb94cd1ed21a8452084fd062e20c44d5986905360e8c0a6811b12f24374b118f0d1e7e3efcc619919284a63147d9928b2ac23e44ba3854f326e1484233818124593efe4bc9869224626a48a195f7299a437435096231e7e3c342c889610d2a2964cfe8fbea1c32694bfb82693186453c870983b2fba4dc4c6f97cd2ece4b4c77893db2c36348a7dfd5612e8d3cfe7868f3f0ba63efc97a90e6abef344cd0a912330d226a48bf8317228620c44d5829519c60a6c1d1814d0236260c6a28dad14b236548e28cd11b0e2ce48d28c0b31124b7414e994718963f7c96690b52bee6854c34814d13560a6c14e99471896558489189a922fe0c5c8a188310746046c4bc897f2d2601dcb51991923f2) (ReplayFast.packedGroup 6 0x3344760955f2b1a1afc4d384b7202226ac85690851d822f4c59c93a317824adc385883111e236548288d85234a5cc4b5292c3238a338c6689771222e68b45a698ad238e4b1c9668831096e446c4d3948b1a46344c82297811a8a42d4be798df235a5ba4a6a9676aabf312c7ef92cd2abe1afc4d384b713564214760894d0e1620c4478948b09de68b4bc2885f2b39557e5a698ad238e60ecc02c9ab129a1c2c88d8d85134e522c6918d13208a42d46a298df300a5f3caaf911733123ffad16c6bf134e13bcd16970f334e5f22bb8c9ab129a5dc4ace94e1134942c68589996b15b2ce4b9898ad300e2d8c5b0957b0a9e6092bc1d11b135541be29e906ea0a341444d1546fa8de26a2ac6d58d2f060a54a2d814d26be4c7c7b3833b053a404c88283b726826b7cab089a713521c2c41890c931ea5d2c4d4870b228a3f1aac6d58d052a269c8e28ce319a22ce48d28c0b31124b744d4910527462f047f0941f258e4b34609933526625a6c76f8c2118522694872978328b656846898c4b31be59ecc458d1732ea39746a2558d852a269c4d4958d220a4cd4a2d89a5080e0ac48a288312d4e5a1c2ca996331da3db447897c13441658e385895f32c65274ab08e76a66b0a544d38b39135244149d1978328b6563499a92a131ae0a544d3910513524cdcac6978325420ac4ce592af10c23ffc93b8e5f1f41672e14a89a9220a672cac658d79a8a52846c28d230562269c8e28ce319a24694605988925ba2f047f0941f258e4b346098dad22363654c6b8c4b30765a6c76f88f134964f44be78c291a6634d4a168c1f343e101c13480772d0e4f34a8692af26155686d0f908d068656827d0c5931f42683ace5c9a7108a1ce4ce5933734de164c23d88f134d255f4b5e9a2327c615b4d0752a18db6516c0a69105134e4e8c418870b09de217449c92a1354e425cbac89610c624dbcb94976f1ebe164486e9623117222d445b99f510e24b2c83a86bb34b2118482a97692c3a527299ac295277e5632ba4c8bb2e9156368829783135220c414e82950536516cac69335068a44e4ce391f9227e3e44d4f829b23f244fc7c898a313521c2c18b84071e6a397417c937d239a4ce4c57533585360a749ae931f202647e489f8f91353e4cd2ac6cd13052a338c4d391c516724694605988919a25e0ca2d98d718963f7c96690b525ba44144d495612b1a2f047f0941f30765a6c0a6870b1cee0a6c14e8dad134a307ca718cd73116345c8458345065e0e4489c99c723f23614be898a31a46638c9888317317a01cc69392db1f22562cd4f98851f865d94bfc8e272c31422e6898295220a26a4ab0958d17825e0ca2d98d71896307ca71988b1a2e334466b89a519c6269c8e28b39234a302cc448fdf259a42d496e8fe1283e60ecb4d870b1cee0a6c14e8831169a36b4158908b11e25d3a845d08b1b0a5f4469198e32622349c96d965331094ce63ef916eb53f26a48a29a9eaca73f0cb2997f92c9261d47ec93aeae9f26a442e91452e9d5f4688298f3134d5bd64d286d90b2623c49f75531a6de17daa2bd337223d65d666b95db1b5a65d48e998e326225284ad28f8b1b0a6212bc1c9a3220a26a49d18295134d65d66d692d3319256947c5988529423612c1fd83f135144161499122a4930ef492453dd822606d49225a158c761ef49065123a24668544d593dd220a65d4d6f89a3135a0cac4d4978328ae0edca98839902be5bd2cbac9ab27ba6854d6f9123220a26a4cba89a2b14b361cc5289aaa20b4414c2a93dca20b4f74d0a89ab35be26a4d0a89a308ca20c4361910513564f74c8986312fa24ce4be89a1527ba644c89189a91346119441886c3220a26aca2c903b26ca582c27b993531514ce6d04933909ee64d4c5457d1b42a4f744d597d1130635144bf9ac51a4636b489191c51352268c14a8ce319a22ce48d28c0b31124b745df8fe1283e4b1c9668d13216a119441886c3220a648c5a689ab27ba41ec6c394592cc640ec382936f2c1642548ab86a7232e312c7f4983b19ae638cc45988d1f064c4468b95a51a4e54dcc9a91a91fce479c7e08da530663624ac2984122ce440c88b57d1b4120a6cbe8593587de4de4d3e5ac5b42a26ac9ee9ac5326a68240ae991313461b0cbca5935a24626a44d1846510621b0c88293dd1356516481d93652c16425427b9935299a41b477e95610f4e648c361846510624fccba3895b329e3bbc771920d24da0ac4a205ac5b42a4f744d59ac512fe448c4d489a308ca20c436191053246516481d936f212a55849f95ac5b4120a6cbe89a14a7e71e9c232883120c64fccd629747307e653c2a59a70afa30c5c8ce8187030a5f42cbad097228620c423286c329ae65d4c9191f5220a41b48118f5f0a8e15149b293eb20424544389870521da645c93088d532cd4f769ee9a152c4226944d596a305664c7a9eed3dd342a13bcb1089a513565a8c6688b39234a302cc4492dd2fee4b1c8728c21294a26b46ca9123238a361c6d689a9052a6a146718d45259a344c85a8ee9023605341d1829b26d2482462594a93076304c14e931f2d36637c614914f2cf6628c66b988b2886345ca4b8fb89dd3450c41884ef1346119436194d71dd25e3c882906d26ca408c7af93eb2ac24f9ab10d4a5135a588415a9a1527ba13bc891896113560abc15989a9233a)) (q (ReplayFast.packedGroup 6 0xdcc8b555198d7e546488e846108e61e14928860930d94a564d283290746055494a825f07324c7c0389286a38f0a544d3905122461afc9ca89ad1346119485089a932b7450ccad9a0ead4b2f4c59c92b71a464694b9896a52586344c4d489a7238a338c9ca89ad19a2312c8fb8fdf169a4b3485a98ad238e60ecc6f952325aa3bc49ed8d331a6a50b4858880b304a61d4ccb5031935212dc49f88310db2522c31386bf08ca16bccad94c10b1a40c42b78fb5122e69947dd525f852a269ca45905122464e5492f93471351497e9ca89ad20a2448c14a925f2a0e0c5c82d89a72916189c4d289a92cf26b8cae8886b22c665ecca296e92cfe571427e86e3356253c471c9664add3269418b825f2dd25f6cd48525f935a257c92f89a8ab8b26a425b893f0c4e59fcab584f30b725cf282dc295134e522c9ca89ad20a2448c4d5901112be483c82d95c5029a26ac1d19a08ab8b3a0482495c5265e408a82dc9ad0c4e1afc4d184650b5e4284ae2905b10d2408cbad94cd095624dc49898d50a4620b4d67532f935a3d9cd0a92af265d47dec7284b7127e20c431384ef28fe47dc2dc8533251e5302828cd45272a26b46688b39234a41444d18bc11fc25a949618f431a464cc431894cb1352344c41889390e163fe477c8c0b052a507c4d38ce328b64b1c8e292cd216a36b436c948b263a5dbc625983b31be4b548678d13272a26b47a193311df20a544d391c519a22ce48d2905117823f84b5292c31816507c9638ce3259a42d469189a328b65dbc625983b31be4b5418b948b135224e4418870b1ff21b64a178c13299618c46a29adf1b0a3e0c88d91a12fc6574c8a19507337225fca5a936f169a66b496b93db2b4a4b84ac28d271a2e622cac194e31fb2307cc3a840f026209a4c0150cfb2d6446c4b097e30b264dbcba4897f27c64b5c9ed90cea5af3f3c88b847325ad5dbe0508263046e57e2cdcc47b09de522c36c89a3029a20c44d686312ba6164c8a194b526de66e4bb78f0b25ad3be64d4893910621c2c7fc84b731ca3be4b9e54cb9266235ca6552e1a7da36b4d6f91a91b0a36249705331a6624e544d6893b13525c4425b98e50f664214b9e533199a22ce48d2905117823f84b5292c3278e4b1c61089a51e86348c4d18d45272a26b460590e518264cc461494d12c1a312cb3d8cd72bb64e64c718295134e622ca2d9311274209a4ad28d9526e23e2c88d948b1b5a4fd44d4883112721c2c8a18d131ff2345c7af8d27335a60a2d68c6df291611ec8a19ad0b43f0eec8da4f43a72a26a4b00c9ad12be217449c87a7216d414614a89a7274626a2ac6ca75240d47664d4893923b14fd6b6a93f4a087410c4d650b1967234cc69a942d2ff2202cc1290b09dd76ae4a19532fa65e4c7a9cad3951dd656348288faf2c023d0cc759a1f123265dc2c494f5052a269ad0fd58d20a23bac9ca96011e86687cc754f43a0220ac4c55897f1232244cb648f42ac030cbc9cad58d1dd60ac49ca8295134e0ac4ac68eeb135615e482892af067622ec2c4960134ba41729cad571272a3ffc93b89a51cbe198c8cf4eebab1a1afc8288eeb203658f4c8e90a92c7964764d4991d096e20c4bbd563d9dd65b44b1e573988c25ce42908ecb201558f6ac690511dd6406c4d498e5106212dc19786bf134a1b6414a89a72c7a11cc230977b0a421a8476592d78b2623c42fb501ba02252844bf891912265b247a1c32f05624e544d286d9052a269c7a182b107de406a7a1d6f52152467c2c988f108c211cc333866120ba61742f68f4325ae519a775ceeb1356616cac64eeb9dd626acac686bf20a20a544d39019210a69444bf8919122625e48549aa7341e12acb6e9121348a5472d28c9ab2b1a40648428295134e522c1588eeb080e3ffc846915b06866944b3b831723f239d47de8287234e693c17c8e8f1cfe5ae280cd58d05623bac80c9a9f13553bae14a89a7238a338c6d68c1f16724694ac689a523aa3fac4d586bf19a226a4d4f8eeb30b65c4425b8831129a1c2c4d18bc120220afc8b78fe117a65a9436c859311e24adc9c992c7259a65a44d4958d13565c4415f9a9f20a2616c85689a7202223c436c8d950d4e13bc3508c4b169a4f4cc1d98ad300965a6bbd99691ec64cf4b96871334393bae4d493a3052a269a828d0512b1a3bac4d190a9274a26a2b09d3651ebe520cb094eeba0a256347759a9f13565b24b774eeb852a269ca4590512b1a189c35f8eeb2c363bac828958d052a6a7c4d59977134e189c4d286d912c64ef481088f12ac24fdc239991cac3741247408f4d215223c438e9aa72c36416c05093bb329a01e48109561320267947fa56ef8c4e269436c9444b3cb0c84a574eeba0a2563414a90111dd60ac4201833b33ca5634d4f9050b3cb50544d54eebb53e26acb6489ab065e269c35f83a3354e23c48548627134a1b64c4d859312c24dbccfe8f6709564c7cb6e810f30ba3d8c1f787132e4e48e27fdc9a711e2368c861888b2e0955a64d284c50cca55a2c8ec9a910626472d4fc9a9096e6a7ab1ec9a9201e58f47fd8eeb33ca4574b6b5051a9424144ac6985b135558f64d484b7106258f44d298eb33ca5dd4b7786ff341d4146a5089a92ac256348088bd3167226ac14a89a727462f0495b84b7056242b46d690851b2a41448d297312d4a4b0c35f91c519c6) (q (ReplayFast.packedGroup 6 0x446c96a50a5a2124afa8d1cd131d2e50cc68989a927b64b048d19116b11f6384d5b57af93560e8c08d97af280d515e8429456a6834d047378e88aaa3210439c88212aa21c74478988f27cd461e8109187278611cc852507f8daa41fa9c5c9a53512164c36c97a7271667f423993e6b56b186c8cf58c9b1926ad4ceb54939fae4f1277dce5d1349589645d9624adf747bc9b696faa833344ca0c89a8a0e726b4a5a95d2af071ecc3d8911e9dff5694bf78efead1f42d469393db1f0656147e19713273e5a3c6ca907b2f05509eb6a92e32352509c8394eff9a4e56147c5939ea4834b548f3568fa7da5a3a9cfd6d525c646a47f39427a3ce4b54aba8e2f284d5a3e8d492d52d1d55f6abe939f1ebd57c6af892d4a67b4cf4a1e9240ae33164cb8c54c1ab4a490eb6292d4afbf1c6488f5419a7b64b049d79418b0870a4c9ca4e2fa236361acc7cf97331d69aed35998e9c4f3f14d354e2b823238ac713913b1c5d6ade71e9ab730865f7a9f0c7a733d64f82bbacc21134a43947f557198cca4f243899726a20b338c4d397f322093bae77597eea35f46bcb2c9718b1cb68d440392ceaf8f338cbe35a4db49a17aab99c9a50c3e5ccacadd07b1b2a509a8c4d189146247aa882d1c5358d608e8e298229cc75b14b688d84ab674714bf75891a84e55d29f4d78727d26242717ce271c5638baac8c2b3036e5642835c9ad1d4241aacb5cea31d4e65aac16ce23029e60b27e2cf0125da3f12abacda72ae9431e6d290c6a9233694a4852d59b4a55d2aedccd92bb538ce6d68e32a35336b48d44edf9dbe4b52b8cd71925a942d685a92d4a5a73b7c96951afae324b4ab8fd71f235d630eb8f8d18b047608c68c591bb23626b2c81c2b132056806d009394ae0f5c1c4d65a15b42a26b2bc9d7931359386e70d98c2a58b4b14ad956a9ad5256cac33d4cd30cd45b65f28be7318245b28f4c5fb0bfe47a2c2ddadf13454e569ca985b0362398c882829532b5616e9ca937930b5597e4d3970527cd616e4d28e63220a4e54b6989ad1352616c41884b72cbe6394bba893f1356490c95794c11dfe3beca4981d1039e491a731ce6334a64e52d59c1cb03924c7a808c56b2019398e9ca9105135a398c8089ab3135220c414a89a711e2522c88289a50db2164c4b095c530ba5b5ad59c1af035a4c7a731d3951cc644148088295134e4e54115822f135a522cd5986a50b7259e44d44e6383562692d59c5930db223c4ad183170bd64424d5956fd8da226e2869d0d32dfa096c73180d4a20b441414a89a6a20b4e5488293791359441688289a928b656a49ca991326f26a8c7d4859310ba258482e96d32342522c8a1870b1062574c3d993e310e20c5ca839075059e11840fd96f4b2274e544d281af035a4c7aa2dd45b052a269aa2dd39526f2441414a945b2b52644c9ca96d323420c5cc2a89a910621c2cae98939228664543d99507341e4a14cd6946f2dbe4cf47bf8f62ab534e549bc95a8b3b326b441887a712721c2ccec958d09e66a72ad4d395220a5b4cad489a8ab1b26b4ac6920ca72b4e544d69a752246189c35f89ab20a213ec4c1967f0db256acc4d89a30b7a0e8c4d484b70236452cd09567fa0a213ec9ca89ad130669d489186272cfe02844d2825f1352540cc4f89a2a9cb53944d65a75a0a24e544d68983052a269ca459a7520da681c4d45051a72a26b46a290511356361c8918295134e522c92f897f12f236b447891c7074626a4418995b062e541c80897312062258436c859317826174b6b9295272a26b48289123052a269c92f973112c21b642c988f132b640444d4883130ba5b5ca838317238e26ac08d9143127e0e8ca4586bf065263bc14d9a80b1df0a6cb06840f31de47dc27986a120466a54b919109056a632ca8094dd22b20d9491c923b1d1e4baac77c6bf06520a7418b811b2c1a63bc2de936f298a3d9ca6152959b2a4a54b5286d90d4a52bc9ba56a5a3ee5a94a8c985909e638dc71c8e3b353207fc94091e32d0d5b5e4d484b7127e20c447886272dde467caf3973f0e265b5c48b8f3711655cc659c905122464e5414a995b20225cc45e98d23135a269c4d49143096e20c468991c711e2497c6d6897912fe471467186bf1a8a334461091a5295a418496392cd216a4e9427786950d421a9ca668b4d2e723ec462590a125a260ec5e098df256e4f6cc56964733f14e966a290511b0e448c14a925f272a26b44bf89791b5a471c8d28d95134a656c80889a9134e54649d28bc12c1a5a9294ad39532b640444d489a709fa0284a8c93a517825a928d2cc21272a4144891829532b6348c4d689a71352450c25b88311a26471c478925f1b5a25e44bf91c519c61afc4d58d451672469483d9adf252a2f4cb988c4b23ee52b47a9983b169a4b34c6f90b52ef61a5435094cd2e723ec485093db1782569495b98a5315a591e6938c291a2e591cc45577b934e47146718b39234a5cc47a992cd216a2f4ca56983b31be3344b4d8c21134a348c89184b71062361c4d593a52ef62f0495b98ad1852591c66b988b2622345cad28d2733526294b248d331a6a50b4bfc880b304a61d4958595b935a269c4d49143096e24fc418948b0c4e1afc38e9ad70f4e21ac811912d296e5334cad95632d121d4c3f09078b0bb11849e9985d0d42519ad40c3290746026c04f9a81337e) (ReplayFast.packedGroup 6 0x4a8c9929021204a4a5c9f292c9341a4312951c593295e4a8c4d489a3106216bcbe1912b27cd4f9647885af27ca424ca695325934a161c9929272a5f726b44b092fa9c9f393cbd75a2bb45626b2c27d7ab134968ae4b09a2aab6326b449c94b52b61664e4d6863112c21eb44c1958c9c8726a404689ad127205840da8f6904725eac11889a504c64b9cbc18e42b5136a247a65505aa0a3d72c47cfd717a647c4c4758138566604accad2dd283e68e4cca9a48a06f40dccc953b9935624e446d89ab0e164ee2a9fc29d05364ff498f8fb300c254fa97ed9230b5e4bf2b36cce32cd95efebfc97bf309d3fae7f592c323aa302c96e566d99a24b34b3655098b5e54228f2d1e51346091c9179604aa1316f4a845aa98ffa1ffc9675715ae2a3c02c66ccd119c6348c68998df216a3e0c96f91a91fce479c96a96c52b4a4f6cc6695cca8eb268c1d19474a9336384b8ad71516994d2e691958533264ebc9a54e699cd2526273cd6b11cf26aa2abac29327295c1e1f797069e9b0a4c9ca55d98dc6097ca51563fa95e39744d2963f134657644d5832f1e9a6aa4b2d94a1037639bcd60595ba5aa656caba4f4da95e39744d2963f134657644d583a3065e26a441086d90c36260c8a2893f294667247a6863f2c5a45aaaecd4af1cba269430d86d92bb20cbc9ad962f34f658fc4d182991352387cc688ff726354d6ed448e5d134a26a49ad9457134d5766aec905313522084a578e5d134a58fc4d186d90c360a64842965b22724d3c2dd9a7b2ff6190c9d4919f056a69529a7d35b13524d3c7c48f5f2c863dac9b699daabb326a472e98d11349414ed448e5d134a4d6c4d49457134d470ed4491c320a63f3caec86b70cf617bcc58926aa4d3268c934907d100647a2bfdc63d0c8e69eab70d1b32dc25feabd1dac72f465c7a917c9f7245d4fb674b943327b65fbcad28d272b0a3e2cb6a93ed1c665892920d1a92481613e9ed92df2b4a46a4b629241a4823f9ab12d2d51eae3f9aae6d4331a4657328d1d1a32b4945d63719174a17f42fc4d457bb823648baaecd1172bb25eead65dacb13496816cfe9186a95f0a54a579a050cc65894c278fef062e5b640aa829b295e68142c98097047a1b64310944531266784cd089a92cf24a42c27c9ad309e6accc319ab4ac4b52bcd0286632db205544d59625117615e4ab889ad2d6a0ac44d49359129a1c2c957920b26820a74bbb861b21e13fbea579a0535121b644d395df0d363fbc4d68f11309e6accc3193b49e2352bcd029a89134e577c7f789ad05621b64478847b0b2617b47889155135626a49ac885f29c25ccc9b74fefa95e6a244d3924d2db2055436c9a0511e211ec7f798012ae16816d0298d905265b640aa9a0507460a6ca578593012e08f436c89a70c422584ab0829d334267f4812906f05620cbc94b8399135245149c58e89299212dcb3858819352186c4d388f10b2625a438e988121566774ab497050cc2199c83c9a1b2f8a20f442487eb117e5ea48c290c0a0df6a24a578621012e5b6411e8155340a0e8c14d829d3342558414989610db2164ccfe902520de528c3349033062e269c47899e31352579c49f94af35121b6431094a30cc225842c999fd134e23c482c992321424e2c2d78479296a20a4a69965721dd579eb3c93d326ea17ccaf39719221259ac7b992bf1ec2472c08b8e61246d59e635285b90b7659e2cf1c62120d201e44d394a3230225841d188f10b260ca41cc837106da0d7c16789a9056a46847d9893f33c6484ca64889b111e5c1488c95e6a06752bc4b086212db2055414d89a711e2164c04b823d0db21c74ab0829d2e0a6684d0d94a320d267f481999dd2d9619849ea995f204620f442487eb117e3adc87689792a496816d4489a711e252bc2c996d902aa1b644d59a0531e66a8c4d682b1062e0a4cb5a95611352583c4a6870b10620a6c14e8f9b0c36617c8109025230e473ca2c94bb2a7a40fc93c96bd1ec61dbc80499bab0bf1994cfe9471268a397cc2f5aa3934e6a244d594af340a63cc47885932db2055404b86d90c42258449d885d354646847d483172d760a4cab089a92c1e1c2c86c9a9328e2552c810927927f2473ca9e5a05b3865b6414989ab340a6a244d388f1295e164c0aa8097047a1b6431089611276468418b95611352583c38590d905360a74d4999a124e667f48c09187239e5164a5d953d207e49e4c925413a21211eca09530f935220843d6930f28061464853566da8663bfe4d391c53256637c9ed8efeadb3269ca579a891346164c9268293062e558436c85af2f865e9c895910933c226a4418960f27ce3accaf396d8a95f2694a5796b52cda268c4d289a9309e583ab36c2953512268c85094af2152189c2d789a5134e6a9c4788faf2a863d7c4d4893f228a12bc9e094b732de4084b3682b1080e392c36f8fdb2ac25c3ab36c9a711e21c74cd887e108e64132a57c295295d485e4499216a95f2694b0689ad1352269c8a19a89134a025c4d190a104be0c5c03b94af2cda42842d789a9134e450c478893f0c4e1b7ca6b95ff352a52d49e084af2b9214f4a5b8f2929a559b6b3696e2ab9b468c75695cca583348c9ed92c1285a5d9469394df1dd5675e68989a9260a675cad292d92bca4e7a7edc5fd1fb557366918d1313524f6c96095cd2ff157160fe9244b4a7))))) (q (q (q (ReplayFast.packedGroup 6 0x260ca5194450cca409440a88172eb61904b3e548fb1a239744d286d9052a269c478807905ee0bd4c21948f05ea0a747b38ecf1db663d47b3931f021a0a6c9b68edb1d9e14247538e9f1d4a610c1238e5d134a164c36c955900f20a544d382932ac2260ca51998b12c2539498f810d05364db4c218247052a269c17b82f3053a62ac89c937b135244cc41089ab2d6239e44d689ab07465d6ccf88f44ad635ac4d4b9a032ae55396a72975b233645747a492af2bea53244d489a512c2208449a990cb1eb26b4b7f913926f263d44d4548fa91e4b94a51996b12c23b9488f936f10d63b0a972c295134e23c414e89ad2dfe4b9498f91391ed25f7cc7b590db21a5172a47c295134e6154a478e5d134a610cc2a863112c2260c36c82f705ea53a49b7987b31561aa4a979379238161ee72e89a530f6664c4d4587bb0aa61ec3d689a8b0f753a472e89a5308661543188961130601e417a82f3240e4574c3d89ab06520a6c14e93fd2a7e5df44d5832905360a749fe953f280e0d84aa9577da80e554c1b182cea9d301e417a82f31cba2694c2a863112c2260c36c82950f7e53a440b937f354e563497d920713564abc8ae83a307325df41ac9406aefb2584ac6920722ba0b3c1ad9406a9d30a544d38983135213eccc35559852a6344aac89a7108a5584ae894e91df7447c77d5559898e3beac68d843029a091c17a98d1135a55644d4870b2ac20a4c14e829b1cba0bdc9bc8295209626944d38821266e5df4af58079098e4a6498f91391ed263f47af992723224582af5c9a90526208414a89a705ea63444d68e5d134a0a74ab0955930861c2c123814d2bd6596c98f91392ec60434a2e909d0b2a397c9369a2f32a95df61498821052a269c4d693792fa60bc4b22829d0536412c17b956130861c2c0a6965b263e44e4bb1810d213a63f42009927352e065c0bb81752ef959161d39644aab36344c6c89aab1a3634472e89a4b1a326a4318896113061eb4c68958d13564bec957955934f26a14a7f5559862e610c04787ad1306634497d92af0c622584903915d2b1a26ac1d19a890236491ca64814d048e5564a039a8d24de3d849959981337a39b4a43829520d621a47c880ad134e54bcac588210e723f4c03c9a010ed63e54cf798a8b1a30a74c21824731a26a1414a89a6b1a30a4cb2d913910625584c6889ab1cf2046c14a9a5f3402269c3c39231011e49bc7b09a83263d63d6c7a9356b5a70184d69952cb51b26ac1d1811b351a501a89bc9a32bfa44dac4fc0611c413e364d391c519c63344691969b1f1a3b7a94bd843228a4a5cce189aaa52f610c94b81612a7d4a5ec218295134e1ecc3d8929726de480a8e0cf690b1a4702901c29d05364ff411c80970462480c47886e312c218c42c9826304be627a901d203134947068e0931ea52f3ad47579843056a1eb414a89a705263accab08097252e0a544d382930efe1c147598eaf1d6a025c18b82f910665a0c9f390c4a52f268c9f3929720496306c60984323e2268cc5589ad2dce4b3cc1289a92b22522448b89071ffa4c7c721982d066626aa7fed03f02363ff2a44d1f113465b9cc1295912912043498f5489a3e2268cb7398253182610c34f8063315626b411c94af2912269436c921322ba079c11094a2a42762ac4d69843295e47c44d196e7304a52244d289612b22630434f9213255e4c7cc16d1f11346610c11c98c1295e5b9cc129489134a1b64c5589ad12c21a7c03181b5305a07c42ca822124e55b9e8f889a32c1a2694c6086990d3e62ac4d689610b2667f2776d15d26ae3bb4b735aa9b55263944019a34b1836304c21547da3ba079c8ae96d3240d6306c5589ad23e2268c0aa98c12f5618c44d258c1a3e2268cc60947d34860554a578fdd2f5626927eec9a31356046c4d68155046e4bec7ee92af22ba393ac60d47d2b9e26a2a3ec9ad23e2268c0aa947d12c25eac4d2547da3e2268c0aa8237348626b44d487ad012e08c437182b528fa0a544d398c117ce2f94d1e93f122c64abc74989a922c621744d64e939356046c86297a12ac23a4c8108f6f2f5e0fd4d1f89a50b2667f2749c9ab07464abca3e831705f220cc1cc96831d2653249eb59c39c8654fad21c1b5036e4c7ac72daa931c93f763188961240d3e1e46d8f86b13f4f4ca0d5137a26e61fa9e1d56127854ee6ab093b89f3b451442e93b8b52f6a5c4d158abb1560a4c9ca59279356236c90599270aee3e72c55c293315626acc4f88db1fba16bc15881b92ac20a7414a829b134e690c4d286d92896670cb2d91390c62686420183e513524574385914510625532ce1d9c3052a269c14d829d1fba62ac4d582b10372596ca9f9139327e56ec7b489a922ba1c2c4189776b48762ccc9f589f9fba62ac4d582b1037202844d1960d313e26943719a43053a0a5414d89a711e2596ca9f91391ed226a4385883131fa5ddc31891490d4a543abbbc9a511e2164cbbb98f71cbe1c64c7d911f1dee3b6c769912cb4870ac44d19a4303723af40aa80a12e4a0cecc4f8267304e44dcc4183ed06023df2d21c295134e5584a5781b90142627c371960d134a0a4cc5589ab04726154a9f89610c62690c08696f1135207c43859325261d4a8e2c999fcb1570ac4a5781b9065e62acb6489a50c6225840508fdd0db2505414984030b2667f414a89a72ac2) (ReplayFast.packedGroup 6 0x26b284ed069213943ce87989aca1ab43544d650f7a1ee26b2848d0911359428685089aca13f427c4d65065a0ca26b293bd06924ed597e4a989acaf4b25444d652fd90d226b2bcdc92f13594f7648289aca4071ecc4d6528d926a26b29c1c959135954fe48089acb38718ec4d654358f6226b2823c7ad13594e2642e89ac9daf219c4d658a992f226b2920c97f135941ee52c89ac9f8721ac4d658d38c7226b2a4cc9ad0c761eccbad5abdb57a5262a43d36d290d4c1698298d331923f0ca1397131b2a545483d9240b52b502487956c78b8a17daa04d561281241a4c21829505360a4c14e89a734e6450c2d796c7352a269c8a198431d423a7c88f89a5265264fad4ada95134a464c4b0859331523b5c36c97c327123ed482399fd0b9a50d2d4ad329327d5b1e34e96c6a0e7432c83954099306502441c86a50d326a5411c8295134e23c44bc897f20d20a6c14e8a5b1052670cba0953f34e626ac9c18333251a480c9ee89a50efe1c4c2ca907f2f364bf2bebceb11d6a5f5aa04c6a50d320a544d394092f4a3d3414d829d34e55e9614a89a711e21a9434c91eb2f4a3acc38982932ac2597abd2c699052a269c47886a523d629643539543252e450c7b197a5252e1a6414a89a711e21a948f58f630d1a3d34ca086a72a862964a058f170d320a544d388f10d4a47ac7b18f4d14b223fc14d82b3327e4a8a78bd50705360a749018f17297d6a561499394a81323c4b1c847334fe2694aea8f4caf4b5744bd2540ba8165024d4a94a32bb24424bd852a3a54626929b5c5af0dbe11ec9b588f1287617bc78190972ba2648ca6b9143352a41b4a5a95ff34764cec2e785cd1ec6408438287130eb620a4bcd9184a0d30a544d49575056241a48a29a7d252626944d3831729ee41a4d4483ef065e596c94989a50c62258498f830126f2056c08997913056505488885950802486404789a529b65e7c10e927124e601e436d958aa28b69f441990692cb645144d5893905263a34385931f23b65f04ab0937902b63e7442e89a33216091c8b05a7da0d24a4c4d289a729ee6262834d293134a1b64318906913560cbc7a68961052669f42c9919f33fa0a544d39aa711e248ccc4c89a9107255848a290a912fe25e4484891932aa5bd478993e527f216f49b783991da658b2854d0691e9a48cc4d49145313220e4d3e8295134e23c4d539293134a1b64c5586312152164c4d5832f12c267249bd960326de268c7b38ed307464c7c1cc81132c5a61fc48592792de948ce94989a50db262ac3188983246569f683489ab07de4de4d3e51df93460544bd7523389f64a64919506985260a544d388f12ac255d483489a9052a269c3858939228a4a4c4d286d90c62258404798991062476c8ef97c11e4a26a48a297c1134e269436c863112c211cc772979708e611e415889a50db23dc42c394051da6642403c840328255e5e81085190ec53c96bb690211fea1d8c7928f631d8e164c2f64ee58fd25014807576d934a161cbb65069a0d24a644d15069a0d226a2cb6d8992ac265b2834d293134a1b64318893920d2528c42e90a91dca62ac9a19797052a269abcbc5930b5e1b6447897c3228e411c7da85c52f2d4a4eaba92931346397489f885d27714d2eac291d326954a4eaba82b125260a544d3938d2ac244fc4d495750e165ef449c91451cba404c42e81512dca4804b3b9899106269148ed97c105ce642ca86921f2a3e54a48485293a63e01849495201852a269c89f901310ba48042ca94f4af7b26a47469574a0531b8481457af9e9a268c12397aea27f5b244d5576b88f25dac2e6900aac7f58fc7a65013852a404c7a6913f2f7a26a48a2989905265b249dc88392ac226ac433886532715ef689f90131e9a5ef448c93b993524514c4c82932d9220e49dc513f9e9a65cc4d157bd9e9a5ef409782b12c4f62cc98f57bd8b5e269caa198ab080a5ef4d539626a02762ac4d38405253213ec4d185af20263da409795432f7a6a9caa750139e9a023c14e90131e9a26a44c184fb134e44fc7ae8f2121be661a89fc061227d4e06a7b8e5d1349631e0479007318d53dec5a84fb2532268c047898329ee4e0411c95f9036a54fa9c0d29909f662d44c189a30c621b649bd58b58e7262d49c08f8927022064c5a89ad253213ec4d197072942269436c99429f13203c94c89a3052626ac4d4870b33e6649c7c4915d21965cea9c0c9ad26f24a644d189ad13520a5439c98b5294226ac46d9381135226b4a5089ab0e164a644d188db266e62d48658f9913561c2c94c89a310421ce48ae8293324d3e667cc92af06860d148b893911f0e3d94d6998bc9f0f52844d584fb2532268cabe82931f0d4e064d2840732524e04844937d1c364abc77695b9243962d615889ac9d3741b44d65965ac7e6b328f9c07723e66592c7cc93931f151f610a806328f93a7674e8e9b31694f2e9e5913ab237450cc8d4e398dc61b7c71c5929a65264a276cce5f213a596c89c5299a5323b644d6984331a20a544d3948f05ea0a742c998f71db26152c7bc8f11cba5bfcb2d9139213a63dc72f8719210d4a6672e89a49db3523c72e9192a91f523c76c86311cba269276cd48f1db25b4c03c8295134e0bdc17a829d31a2610c94c931f2b263da44d589a9266e3beaa47c2952ac2610c72e89a50db2523ca57963f135a)) (q (ReplayFast.packedGroup 6 0x20c4a668465354a48fc83186d11e7a427a74ad8592a2a3a52a14d711135566c64d49199315249044d39143351223c423d95d12bfe4134cb8853d20aa4c8ca41972ab34b6a244d388f10e3a5c144d499a533621f8c3f987f72c9a50a2c83da890db2641ad71c9a9134e450c9019ae31f86683ad71c9a71352450cd44920326de23c4c2b8f4d05360a7415a970d35c61654c59914f2c4e4db4ba65ae393523d34d4489a72406541c8a1936f011e632c17688f12ffe6b8c2f586e3017a0352d71c9a91e9a480c15a89a7228611e47af8f692c4d5c367a689a9295e6594d6692af35ae0a4c6689a892a0e0a6c69189a711e23654c3296fd1a26312c8e28bd319c65c3415a82b323c66b8c85b9a5b2e464904c5497a520c23f7c9668e8b1d4a3a7c25794b731d22d349768f01278e60ecc6f8f8d2e5e0c5c04796fd221211cca80829d01be47bc4d58d851f065efab97d72f0b12228c8268f3925f221449788eaf23d24214755925727821a847595085934e26a48a19865359a3d8ccb798669d17269c4d491431e9a3a2c7b4908521423d74a3b89aa9d17683c4d3570d9e9a5c34ab896ef0666589ab86c9a9295e6594d6692af35ae0c5c7a68393011e0be418089a72ac2609c1498cd13512541c691914311e23654c3296fd1a26312c8e28bd32e1a3ea416b82cf1cbe3a2cd2d921124064904c54936f30ae46d48b69ad128e269ac7558fdf2bfa52b4c1d8e731d32596cbcf9ab91ef2470cb365471934e6a244d492af11e2615c7a69965062e023c17c93212ac251c44d583332c4d5c364d49965359a4abcd6b83171e9a023c17c9321134e558447898652e0a5c344d297d31cbe614c85f8f4d13526594d6692af35ae0c5c04782f9134e5c344d2956111e25c14be98e5f30a64c84a3889ab0666589a759c69520153abe4d489a711e23abc7598ff31e5a5af43a6874b27855cbec549241359a26a4d6b8d23134e23c46ca972f222647a6a578c4b35123c0497693c7307626a4d548cd117a641847ef8d13134e47147e791e928a659b2889da890bda1a4c2f858e993520c5c4d39a8911e211ec36f93230a7a41347d488a305a217b440098e9222539ced4484730dbe57447398ec7201557f6d4486d92fd5596e5a69a8917a663845e090a1341d6b465e98fc535a22d3285fd0bf30e63d8aa38c9a711e226a4c32870b210a51c4a5a84792d795f4e4d389a9228623c4c3290b7114e480c2c79a0eadfb4a646a25abd93462efc2d79abcb57726946109abaa6ef4ddcc705577a78a5a72bf5c5932fd5456603b831722b1555636c955527a655f47b1569dacf65a7462598c12ff958eeb1d95772dfa1ab2a9ac9a3048e0434a9a5645842a079ab2fd79b2cbe481ac5acbc11fc557c6af88e32aaeb0ac4add95751351490e19d8d95248555d69bc9575011e62d4c1389a3053a59140a697d32cb620c489c95fd263d5916aba83012c8940766718cd11f1a573474ecf831d39666696f9242a33b6a347b055bbaaea56ec158829d0536412c4d5948b32522694865919d1ebe1c64c2a8345213a397cccc55bbacb64c7a8ced575316a0ac414e829b209626ac46d992926f255841498f67263e44e48ce95bb213a45744d48e5f0e164074905903f0aee49142ca883132da512476d8ed5348e49b274ed2df2981490e9218e32abfb427408684012bfa6a5aa60d4c11c653a5696a8e32a827504cc214e999d323a5474e56ab90625aaac81d08d320655d2cb2d9652c7e40ba8f3d1e72922431a719d1e71c6646a2889c80b100a3d8c30688011012444ac38d87130854f86ca093e0b2fb65f4c214ed9b28241a476c5411a822610aabed52f2af95b0e20396c313593c1e1978f07135952ce1a294b2b2e352bccb889acb54b52bcd525a41b1566902875d2fd21d54c36a57930d135951fea57947e9fdb3fb44d65397a95e4e5aab8d57113596a2ea579a8ab2cb65947a64feb9fd65dd2c94d575056241a4c944f178ba23ed27abc47334fd3f9e5df988ea3cf479c7f354afa95e3d328f3d1e720d23d5ad5edabd13596a56d4a89aca81750244d6536ba6d626b2814d02913594a5e94b89acb16b41a4c5a554f935a260c36c863129de41acaa758f9b1f226b2c8dd91b135965064b089acae2b5c544d653eda0d24fb2bc1d78313594f869f089ac9cc741a47314e33a0d238caa48d0692921404680889aca3b347644d65ad1b5a226b2b77d6ef1359615ec2b89acb2d765ac4d6570dae1a26b2824d0491359636683498d89f5741a47d55501aa0226b2b7fd0692dfd4c6698c89acb54b6a944d6555baab626b2913d22713593fe67fc89aca0e341c44d650cda19a26b2b9ed73d13593a0674089aca09741a48255809b01226b2846d069211949d68349274a2b741a48ad5253a4a626b2d20da41135966b6cd689acb4b7696c4d65333a0d24ccac2ad06930a942b683490aca94341a4a504f4f9e9e26b2b4fd69f135940ae81589aca90b52144d65541a0d25502806d00d135965e6cbc89acaa0f541c4d6542ba85626b2c65d8cb1359648ec9189aca3a347444d65143a28626b2be9d0692fa55b4683496d0ad9f41a4b675631ac6226b27e9cfd3135956ee83495baaa2354444d654f9a9f226b2a5ad4b5135952cea5989aca11341a484454a3a94626b29b1d36313594e169c289ac9cb741a472d5193a326) (q (ReplayFast.packedGroup 6 0x6abcc1d98df27b656944d391c519c633444d291d5183e4aec7ef92cd3256186c36c89a91cbe10041fe840333fa45b46ca93e72daa2f04aae58198562606493b5537865e54daa3fd47f336242344d2861b35121b6414e9561052626a441889a7230e397c9da88f11f465e9c2c9919f0bda67f4d0291812d7a51647fa8ec70e321d8c9b794c91ece49f489c916aa30f51fccd8908d134a186cd4486d91e9a0a7415889a91062269c4788fa30b72461cd4489a50b26186c36c89a9281e6b2ccfe911f23061c649579400a30f461c76c93b4a30f269cd4488f1211a269436c85930bda3e8c2de97a71e9a558414982b1135220c481091872d7a3fd4a2c860f1f5261fcc098e5b263d51fe7a699b1211a269430d86d9053a0ac4a3f8ed9276951fe6898d23134e471467194af189666c41498cd1211a26948ea9a8917a6307c95d8fdf259a64ac4d488312dfa51fc23d8a35169a3c047139aaf3076637c9ed95a525b260644d28593056242b49898edb20d25a4276dd53724ed51fe14e95610562269436c947f1db623c44d34edb9db63c7c7918f1b134a186c36c82b11352269c801970527923d8c25a98552dea4c2c9a28e5f209e5e048b799d313553b6e9b78f671db644e4a3d909caa6f26ac6c2911b2a6e490a989c9a50c361b64b1f8e5f28f667f49898edb24aa5502c0cd9b1053a0a6cc0c56d5a8665fbc693958525b25b549f692e31c5e6244719508dac7e3d34047829d05360c5c15889a9106262647d58407211a4e34c81951b266626ac98f915b1dea4f647c880c3017e4abc1cb83910e165e048a98e66b3a70cbcce9547f934a6a2436c9375134d66c64d388f1135266c415a943524063d348239741062e269c9b7947f35c665cc7a6547f934a6a2436c89a930ca6b347a6948b096e51fc05e973d1ed2163498f98cf0bd5476641491d8b3636b8ccd895712ac25932ab8dae32ae20ca41d196ef20223dc475a8eb11d5a26a4c32985726463d340479199134e450c47883170536541c20795612d2a6a244d385bd23c6504cc3891751fe95a561cc829d06e20b44b4a810f2226442423c95011ebe037c25794d5296d444ed4485891d6a3ac44788f4d22265d54a1e987eb36355844d4986535c6615c4d399b132de23c4b828f630e0a3fb2b26dacd13526b5c44796ef30ca615c8cc98a9248259347b39609263d5936d6689a935ae407c4d39143351223c49b78fcb2c9a11e4b5f94391e1e1e047cf942ab3636b8c8c999731e994c8e4d389a922866a24478986508f65744aff904d0a7a4c8c9b78f5f29064e3ccd88f032d7e4edc3ab875333fd615e452889b216d6b8e4d49865295e6b34b7e8c4b35122f4c7a689a71b2a23c48a19ae323324904c5498570b7a16bc149936f0d422f047b384af27823f8ca5b996f35526924d35981d30764b14b9193891356361c1d19561263e3fec086987f1e0a344cc6f87e920395c8ed448bd3295e615c2d78bc11fc626a4d719199248262a4c3289a722864dbc25794b735526924d358c4b303a60eccb2829319a23f7cd6686a1278265bc03c8f670d2616f47a6808f11e23654b7e8d13238a6b5c85b97231a46397cbd289a5062e63a4ab09aa524ae50a4d5c92f3263e0e8c087966d10a661fcc208fcf25f238ec89e84732ff13c16782847b0a7a5d548124f059e9a61fcd448bd317823f8ca5789a923324904c549865095e52dcd549a4932de023c6258b4d31c26ae42c98fed32c20c5c38295011e0a44248895857a95e26a4d719199315249047a6808f134e6a244788d9530ca6b34b7e8d13189647145e98ce330ae26a4d719199315249044d39143351223c47e195612e1a11ec36f95ff2ffe65c444c94ab2e5651b429b853d24fd5c364d49ae3233262a4920970d13523f0c4d3914330ca6694d07570db5122f4c5a68f0134d6389c9c48d8713563f0ca5789a935c65c347a6808f134e450c4788d952dfa344c62591c519c6348c14983170536541c6688fdf259a3dbc4d391c519c652bc6259a8917a62d347809a6b19a23f7c9668d232712361c4d491993152490447898651a2661cc7fd93d3095e52dcd54880910022014c8394ad3076637c7c6901d1f064b7caf89a89169a3c04a578c4b17a63d344d29ab9238663845e0883108ca418a9e9c9a71f8626a48a19a0e9edf34ccc958f831ede1b6488f937527a63d9c884936d2a020a74a9580df1eba616408792df1c664b54b6295a527b6637cc1d939334ae57127b7d3891b0e344c4d391c519c652bc6259a8917a63c04d358cd11fbe4b34c958f83135626a48cc98a9248261944d294ad3076637c9ed95a52d8a545471992d51b42368c7fd88c9111a0e341c58f6f096a3d84a5b8e3923d23ed2c2bdad730ae42dcb918d231cbe418414983172a0e33447ef92cd2ac25c447d487131146224416897ff1b4661cc5a692cf25da3c049e3983b31be6a94d5c966d203a3f3c8e18d870f064eb2b88c9a7238a338ca578c4b35122f4c8308cd11fbe4b344d483172f4a4664c5492411e9a023c8a188f11b2a619468999b1169a4bb478093c730763e34c6f97052e22361c7c1989d1356596c9609ab92b4a4ffcb628e94b13b344cc6f89a7238a338c9668d2311e226a47a6966d203a62748e15aa593524664c54914330ca596eb2d84af296e2d348a19a8917a6596cc708ea51782) (ReplayFast.packedGroup 6 0x26a42d797a720fe3ed42ff82930e16236cab0883129b21d942e387810ed2482cb20896730353c869bc94a0b4d76154d3598ab18960a54cd88c0b1e422f4c7cb983913560cbc73c89a3177e3f8cd33941f3076338cb648b4d311e6234c7096a923e226a47148e2d2f9a361caa88fcd1f0a3dcc6ca97fd30725b444d557fd934a307caa297fd2d825b12d35d8ab18960a54cd88c0b1e422f4c7cb983913560cbc73c89a3177e3f8cd33941f3076338cb648b4d311e6234c7096a923e2269c4d48e291c5a5f346c395511f9a3e147ab930130aa3654b6256c9852a4efac1cd839052a269a7f3cfe7134560e61498d13135238b4c1c8f2117a655446a28fcd1f0a62ac6258cd12d9269ac7ef915f134a52b4c1d94d1052a338ccd898df2d36302c96981b1357650ccbf798c92b4a3e2cc2a8d951cc64b7c96a91e6a2bf6154c7956c9a74655e65e08fe313462f4cd2495791e0160c660f89a517a66abcd1c983134913c86aba8295134d55464d4829505624a644d184fb134e0a4caa888211e4226940d884072d92457cc935ad7a03e610cd6b94cf2c0d67b636f85af33da502cc21936b2ba23a7430085d1290e41947b595feae2b0104a95571d8b5e2f4c7e2971d2e29654e4d1846532a6455cab09004a09b269438e88f1209a26947e192af2286567cc21910908f23d7c74d8f6730ce2f4caea85e91d0e58044d5811b053a0a6c99f4e87a47e268a826d04d2c0226ac95783171f86450cacf8e86a47f533486d58679ebe023c5a698e1177e2f04b068831299a12b4c3390db247e01e437180e501b13a1e7438bd330a2268cc2188312916584ca668e9b095a619cca8923e9d0f2d34acf98e1177e2f041d1883129163a1cb095851b086023c957960113560a74d3c829b031e6144c8c4e87b38612b4c3387e124a55b166718d45220a5fcc9698f8325be38cc96a96c52b4a632468997eeacdf610cb37808f203e567cb0089ab299e4abc1cc83f52f421c7474397b306423a44cf3831134c65c2c7c957b3a03e567cb0089ab299e4abc1cc8e8707ea610cbd99109054605fcbaa901f2b3e58044d594cf255e0e648dd915d0e3a5584b82983eaf670e64bd080772f6548e692398432c0226ac08d83a3048e591491c9a8d289a5ebc99586011cd616bc74e8f61011e0c5c71d5247a48e610cb0089ab06660d24b038061263d491eb0089ab0746046cc2192472c0226ac1d1871d11e2567c80f915d299e4abc91e839906be63c4ab0910f2e0a60fa923d607248e018414e91eea89b610cb0089ab2c0e0e8c08d8247289a610c0308151263d51360608172ab83567c80f95c1308658044d589a32c0e01841d1811b248e091cb229a8d289a39bc9b65067ab3e407cae096011356610c2de85af26de51dca3a89a31ece419ca4c91ef1396046c8ae96452f5d5426a8485af2b594fde4d395a7308623c49fb91092f614856903949931a61a049c78759242954566c389ab2e265454cad8e32aa9f269c2d7954f21124cdc4d5554fa08e450caa755518db223c42d795512aea47aa99bd5430e7220847ab85930b5e4cdc38588db21964aaccc995811eb255f43bf878129ce26044bd90f92679664e47885af33264cdc7d690cb2b765552844c32f07de269c39c88210b261b6447885af2aea422493a96cf2f863ed472f9a7b0b9e68127abc8f11ead6b6ed6d96591dbd5d9e691976727b553f6ada94989d2f3a5cd6d56078236091cb0394fcac8b018cb22508987de4222b68c1b12da1422615890889cd339a4b4050b5a16a5964d6d5aad93466b7c4d54f4d9e9a6ab44d558239a46269cb2498231a4e40da986d83b20014b6e6c295a525b647566ca89ab1b0a446cccc4e9d88f61b7c805592793561ce43859926a003348c67190012b9a42d474e59b19352269ccd889a323aa4c34a1a9203264215bcd0753219e9a26a48ea930d208e0ad4ba089a72ac24c84cd889a332f2480ca1a98650d7a16bc7d7903527ce64844d296271ed2683a986c9a9096e66c44d191d5261a26a4c919865359a269c9cb92690ade522cb9e5269a96e268c35e85af1f5e26a481a864d24d220a4b9f5397935266c44d18f4d1d4a3a9c04793970dc61b6436f89a5062e01dc06a80e52d554e5e8ea99b113466b342799396ad575334b55530da4821b8498651d5a3aa3d34d4499b1134616bc7d789a9134e20c415882933102558414e908d134a1b6430d8fb50bfa4f9c76c99fca3ab6204846859313496206cd889a910623ebcc4059b19e9a66c44d49a89134e20c4149956123aa34cc69a91d3101642344d286d9276a445ca85902108e64fe447885931f4669fc7fa92790b7a16e438c987f223e041cd3b53b59e9a66c44d491d523a642344d2861b0db20a741588ed927694756cd8829d2ac20a6c4d48831134e4754478871d2e0a620475898eb0b125fa49995881aac2269c478871d2e0a26a480798811f56640c4d58f912f0162064d286d931014756b7e8d131a46269c8e28ce3295e312c7a699b10526334484689a523aa6a245e98c1f25763f7c966992b28fe11ec5a68e271e026abcc1d98df27b6569496c91090c361b6418b82b1011e164ca9b963f1ee24ed484c8e5f00f25042b1fd9b1135220c47a6963f0526626417d83012ac2348c84689a728fe11cc23d8b4d30325bf468994af18966a245e98e271e02)))) (q (q (ReplayFast.packedGroup 6 0x69e41d883bd2aea48fcc2183172f42023c03982b32b16609c07098bb2faa501a91fd31f1ed248fad55d8432b8e420c08d83a3048e6aac04783171c425edcbe64e21b0864a64ae39083053a47bc0308b4d25da302c96e89a9052a2694d6f8293255e388467191c5183e3fac6258cd11fbe4b346ca8d131a8a39148ae81cd350e30d4d1c4e45b086571c841829d23de0c5c047995d1c8a391cb4b80bd2b155a5ec2192992d2d420ec2189a50db26504820859333fa3d5c4d485af0d86436c28a851109e60a4caba9a0f210655849f3523fa08248faca9c18532a5682ed0589a6ab8f269436d904109de436a7b5c9a302aa5eba94cd2991ed626acae39a07135164fec9f9842a5333dac4d592991346236cd2991c921fe16bcae3938929f254bc74d845d1352411c7e988210e164634bc9940b30123d443b38f3b2c7553e67b589ab2532268c38094f913523dac4d595c7231a2244a884f6ba532610c7b596b71d363d3c4d389a31352502c27d808f33de44247db9a34ad6f268c4d4940b0b5e571cb5b4f6b934626a4a0585af2b8e5adcc2196d31ed64e0ca9f8e5f352a3d3c4d39029063a4e04a8389a92b8e411c97e97931d4e3aa44d185af281641ac4d284fb1042648c37f90ff2bd25a7cbd08e99103a227c45182d1343e4204b468f39331a3caa7b5d843352a3d3c4d3831d2a0e4bf47b59965134626a4a0585af2b8e411c83589a509f6533c994808f346a1b8cac39715017602cca825029a5fa26a438d95e8b52b268cd4a89a89e9f26a427d8f4f308640a42c795c7134616bc4d4940b208e41ac4d298952f624424b09d40b2aea489cb095029b0864e0447889a30b5e5ffcae389a92816411c83589a5312a40a427d97b122121ce480a95c7134626a482384fb261a5e4cbad92fd32514056c919843270242042d797ff208e571c80a85ff0be24424bd85895ab8e268c2d789a92816411c83589a509f662543a2976ab12b571c4d185af1352502c823906b134a13ecc4a94b91d3544164d191f11816312cd5e9300af475e8c8825965b2ca26a29c0d381052a269a9c0d38130853d3eae38f4ea973411c97e94b8aed71b8c134976b0d5941ae820906b2b0253bc8215141b086453c8a080612df63d72ad9d5b32bb65b84c645a358d8616bc832523f8db248fa8ecdac7235d6a56c559a94b5af62acd6b59edb15667b2b8ed8ab2e3943cec5597f725ba4bb48798b4cb55362acd5491d9346941cec559072a09b62ac826566fb15659ba91cd8ab24715706c5595c0a0cf62ac83354fdb15653f2ccad8ab2931553ec55901ea81362aca0489acb19762acc655a6bb156597aa05d8ab28156b46c559ad0aaeb62ac8a15029b15640a2b47d8ab2d1d4c16c5593049f8762ac7e15427b156509ad5ed8ab357951f6c55947ca52f62ac94b5a2bb15668aa721d8ab1c8556c6c5595b0b1f362acc7c591bb156646aca0d8ab328159b6c55966cb19b62acc664effb1563bfacebd8ab33ad5e0ec559782a7c362ac9f0558db1565632cecd8ab33b1410ec559042b0ab62acb005a15b1566852835d8ab20d565aec55996aaf2762acbc95049b1564122973d8ab25cd5406c559500a63362ac98c555bb156556a913d8ab244d3fe6c558ff8a19b62ac8665a87b1566a1a740d8ab1d016026c559808aeaf62acbab89aca4a762ac92959adb15666b27a7d8ab1e9d5a7ec55969eb40f62acd03502bb15640aa97dd8ab25f543aec5590eaa90b62aca4250b7b15642da806d8ab2019541ec559506b24762acc9151d1b1564742badd8ab2eb55f8ec5597e2ac6362acb184fd3b1563f4aa88d8ab2a2153e6c5594f8a96b62aca5a5447b156511aae9d8ab2ba5528ec5594a2a6c762ac9b15929b1564e128fdd8ab23f5573ec5595ce9e6762ac799518db15646328c9d8ab23254536c55914ca2c762ac8b150d5b156435287bd8ab21ed3a6ec558e9aa0cb62ac83257a5b1565e9297ed8ab25f93f2ec558fcaa61b62acbcd53ddb1564f72901d8ab240538cec55928ca70762ac9c1553fb15654fa820d8ab2081694ec5599c2b38b62acacf5435b15650d2823d8ab208d4e26c5593889daf62ac76b55b5b15656d2906d8ab241962a6c5598a8a48362ac920507bb15641eaae3d8ab2b8d565ec559206a39362acc695395805600b49ca51afa35e26a2b6dd8c92b4955de60589a518424394abb53ffac92578ab4ecc0b278a5a74d5b8c35186e4ffca1096daac7316bcb1c91c92b2d560674f8ea70a125602b89d713338a694c7195a39b4724c32c64d8c9135162aec55829d32515516d5d9000b1570a544d389a919c60a4c8e298ab18963344aa28c0b30aa55d45e9998f1fbe4b346899a6b183e2694aa7999520fe4de4a50599597823f8ccca983b2d36637cd6d89a31a8a365414d829d2dfe412c88d98f31b0a348c7c1901d23aa56949ed942d2bba537cbdc554fa53213ecaa789a2aa8b0a54cd85a6b852a69ac1589545080e4562aa2d9b11816269cd3598552aea2f4c7cb8d132eca348c7b998ab18962694aa294211eae268c5e096fd1fc66364c189a491b0a60ecb54992b1f065362aa2cc1f134a66c460589a734d66154aba8bd31f2e663c68997651a463dccc558c4b2a8a68e4c1d92c532563c846c2907f13465bf47c194d9a3aa56949ed829331bd41fe4d589a730aa55d42c986d911e2) (ReplayFast.packedGroup 6 0x3d748d088f10b260434d499a4d352d47cec2199ad223e4ca48f9987f135656d498f8f692f064b9ac3fc29b223e610ccd689a30746046c99486d935824db419981ad11e25e44c3f859503fa5ec4d2651f3a23e571c14a99ad249a610c5e98f971a6a47cc9948d230db2577cb188fcaabbf26ac6c3808f05260c5c14d8d13327e312cb8e96a9283e60ecc6f95df26ea5a3c5a691092f6261bcd2b81fd1fce0a74cdf4fcba23e56d483992e6a3e7447c47891f31f96447cce286d9237e3a0438e8e2320e21fe425493dd296d41c6c5590709f973f2c4d151f3852a610ccd6808f062e0a6cc2a93bf23e626aabd8d11f335a610c884847b2f613f2e7e5911f228e1b64a2599c5248262a4264871d1c46164c9f08f1d1f6a20f4986907c9f97447cce286d9328241ec92098a90e3a388c2c98fcb098a67ac32f8fb5216e20f47a4907ca37f610ccb999ac9d03447c740996aa48f447ccd697a73156491a8c4d11f11b611ec478918920164e242e391bea1cb4394cd6524d98165e9e14a99b0ac4f0a54671511f852a269acb5d96b223d4886c2192213359655ed299956b5af610c1998331255e67144d19ac100c26b5a95fc5b9239255aad6bdad733596766a458e9b33b1388e4d49843335a4104ca08e23257e26aca2382b5052a269cbc18f692c4d4afe95f99ad3086388cbd385af13460e8c2de924d2376164ca3a85af134616f41da996b053a4dbc7b39788a8eb66c4994947728ea046c12391ef24560a6c98f914f2e025ab40fa81fd0402472c8ee85ed014e02b423d9a6ca57f0a544d355a3b35a610c4d182470236685ca3e97aeaf4f49348dd8e230b265e9cad18295257d5e9e14a89a6a49b610ccd693291c460a542c989a711e24934bd395a3257f66b4c218317011e66c492689a3048e269c2c993751f6a4424bd89a572a024afc0f991dd239602b4bdd57a7b086268c1d185bd22d651dc8f7524db08666b44d388f10b266504be1924d2f4e3d5c2d791091ec63ed418b808f2f623dcc38986012a0207cc0fe9007023238acb9392369c4766b4c218e2313565024d399329286a480cba49843335a4104a6699ad30864ca47b4931ea99b5334cb989a326ca1b0c3595749ae923da498f5749a7120a544d399412e92480c82095b12ac20a4cba38a5d2d15388ecd6984326525a8c98f5a73b08666b48209941288e26acb519329263d4a5ecd698432d460a6cd605409b35a58344d194091351571e94c8d44a42f485c96d4fb382c2058c7d956dbb0de5b6a7e5d7a708f23f2acd6d843335a571c94b9a731c463ecec21829b1f664c7c9fe941ca52f26a4cd695c72816610cae39297295e08e44d299411346690436c95973086571c04689a51346055436c9a41252e650418b829b27fa627c3528f5d1c8652ccaa989ab0b2a0e8cc00978933fa0e644d391bb1f6a568c2f590a52395565eac6959722c626ac8ae92af02363dac98494a2a18b610c4d1802f218966b64d49843134a4104ae38163252e6504a2389ab281651da94bd5c7252e26a2ae3c295134e2694ae3904132825584149948b335a571cd56920313516ab6d5689a9095a5d5acd6d9ad1d5256c44d459adb086269436c95c720826504d07936f0b1a66b4cfe9aaf33a214742889064b55f610c28a851f0d656ab641889a8ab8f0a54c2189ab2b8e268c4d283a30db24104ca089a702366ab4d57847b0b2623c4ae895df21aa67f4bb685bd30fe49e4d055aafb08626ac4d29aaf0652023cae389a3134e0e8cca0923d134a1b644d39aad2b8e268c2de93752212610c94c808f062e478ca8080bd2e8148f6a3a8399018a0d7ca459407247a4574a6489a91062632c7fc8fcb299d6abe5a69aad134e269436c95c713464104ca0859311e267f4d5785bd02a2055c9ba97eb08f23f2c7b3829b1eb96abec2189a50db26504820859333fa269c4788d9519c6571c4d199b118162f047f192dd1fae6abc60f93c52a5663849f48c4b2d3a6234b549aad1356046c12383a31b0e4a646a296eb30fe334493c91c5291650cc8619049358e4072d56d8432b8e268c4d5811b134e26941d19aad029a65acbae996130fe464c0cc817d030201e4a9880d8aa57610c4d38bd32b8e268c4d2814d13566ab41d1811b32d661fc8c9819902fa060403c9531062e54aaa98c8f1134a164c36c847b21aa54c2bddd8431346091c1d197baab8f571c14a89a6ab8f26a4ae38b4d134a4104ca08c1f21b66a246058ea1278a3f5c5df86c3268613dc27993e3134a1b64820994135be23c42c98f571f964fba9f1d3e313553a864d48ea105264e8a750d84313561b0c4d28c4b1d4259ec61b8c350cf2571c86d9083248262a40479041328216bc9a184f709e6464c7ab8fcb00f25f9cb7a80df007a3d34149995301b1436e4d489a520821b6486d84f309ee0a4ca0d53e3ac6256c2841c9a520821b642d7956a9daf563476b90729d4326a44d2904132823a844d58295134e474483994469d433a8414a89a69d433a8414a99b09d433a844d490830526269482086d921b613cca0dc5af134a1b6482099410b263d5c47895751f963ed4a0d93e30e0a1724c8b4ea1a10626947508e9f1d46447a97ed2fd223d41cec21808f319652d439d93faa107610c4d4808f134a4104ca0908320e6511c39d93fb3195420e8418d873556269494c95c71352)) (q (ReplayFast.packedGroup 6 0x68d4a8489ab2da647bc4d490670ff267148ae84b3296d6b5ed0b9ad72b8147beae0995d06620cccd60556b9352419cd1a87f9277e3894ce2956b2da647bc8ae84b3296d47bebd398431356657494c829d23dd55ae2d795092ad54a66cd697a71352610c94c8077062e26acb038f910746046c123808f280e6a349298e692ae620cc017817323c60be2d1ac9a9223e268c2d79509346a13dc913991aa0cf447c4d4950920ce435c95f9627223e571c14a89a9308666b492699c51a26591497d8bd31f2e3894abc941f1b0e312cb54983b236642d47c193bf1356419c86b8e2308f24424a8491d3304a0a4cc37957532364c1474d8ea52c92619c98052bf93464afcaba9a0ea1af1b8cbd850679356389497d9067052a447ccd689a914a21b44a84920f11e21c74ce290d72aea20f4aab99ad1352610c88f957514a21b44a84920f11e2553c2f0903d239626a488f871d287a648c3fa87050efe5c828e5c9a32b82046c8e58f8f23ca1a3c8f68e9aaaaf555c2f890210b1e3fd439d94831d366654d0a9a1734d638cc957888d2b8261f44dc5067852a447ccd689a925f6542490788f10e3a67144d590d72aea20f4833900b205a51b439d94831d366654d0a9a1734d638cc957907d2b814efe14a93be9c4b610c06e829513564bec712947d1c9a0b2416282c305c60b741609741277e610ccd6911f06525e8474c94b1011e531cd3086e301ae4f2ca1f916b22120ddc2ca9124ae8326a494c9843249a0a54b1395c725f62f4c7cb96451a26312c8e98d871b2a5d0414a93beae832d34ba08f0105fa507cb548cd130763a5c8d98f83253266b4c2182952b8e26acbd08d872962023cba0826d21a60bf4b6d9998a8fb66b410a806f24f749ecc2152fbb52626aab22c9ab3526493462595092c8a5c742d79abb20821b64ab55645935266b4bd39843249a54245e98c4b338a26ac4d18bc1048e046c7f196453576650482086d925f651f47c792af351a5ebca6f937eac8b26a4bd399ad30862f4cce29579349259149f8942122ba60fa9bfdab726ee4dfaabcd579223d52162d79484aaf35c74abc5a15aa9e6852ab7d0412a1255babf9d627223e0a54ae397f32f8e56ccad293ff2e25683e88f85af244e683aac6d94120825632cabd11f0dbe11eccab94d71ebe447c47885af0b1e5b1c80652eda1ca66b4c21924d25da4b747eb941f30765e1c62598c12baa57b471e5509935247ce8729627308666b49268295223e571c9948293238a47cc61092bd19a25424c4692dd2fee4b1c96698b50dbe11ec38595b520f60a6c689993f189660ecc6f90b52ab6447caba97a31ed268cc9019a0eb4674394b1397a7335a610c92682952b8e447ca848293316a68ccbd181ad021a5ab4c2a8d232236365414d932926da091c8f9988d25ba5fdcc9f8c4b3076344c8e28c21257a334496392cd20f64904c5494471cbe5e94c079aa917a669249e29abb319a59b46c2976507460ccccf691012f21556e4d18bbf0b5e535c46d955b357661bcc6488f1271255d481597d72bfe3d7c839933b288e408490b93c33526118c8c457a3b35a610c14d9329053a3d72d19d9ad32e6610ac46d11f311a3f8a879d24d21e562d68729627249a0a54cd6911f308662d4b068c4b23e62d3497692dd2fee613c14991c518424af466892c7259a542438595b526520a6c68998df216a4e8c4188bc11ff23f5cd5d986f319265ccae39843223e4b6caba9a333581441688f8b4d1fae62369d18bc0b16b447c14995092746268a879d7f721e662d496e584fb08660ec6258155309d54264d59a93052a4934bd396272b8e47cca848bbf1fc64b74bfb89a32816312cc1d955b35766234b548d8717a64414bf997a3235e3e0c14995c7052a3344b2498c331925694a8a8d132bc55426cd695092c1a312aa84d0e5335a610cae38295249a47cc4d5950917a63e5cbfb8d130746046c1238d8718424af4b758d331a6a50b48e99765101660ec962922b02a258240d683332f220a4c6ca910119a2510ca05971d2a8948aecd6984326524c7aa84d9ad30864ca4b51931eadd766b4c2193292dd6582498f56eb852a493487297a7335a610c8f98c21257a2f4c7cb97f730764b1499489ab1b2a5bac14a962730865e9ccd6911f2b8e26ac68983a30236091c6c385bd0b5e542414d8e3f245651dc66898df229e45047ae91ef238a5a6c96996b323be3e0cbe6966f25be5d9ca6056ebadd64394c2196272b8e5e9ccd6924d052a447c8f98c21257a2f4c7cb97f730764b14689932923e267b4a05971d05266aec14d8cd131be50ccc378e9726da3bfcceb8d232c926714aa7923926024134a6756ebadd65acc0d6931eadd766b414a924d21ca610c88f8d9511e247cc61092bd17a63e5cbfb983b258a4ca4b758151263d5baec2199ad223e0a54ae3924d13562f041d1811b048e361cb75829b1c7e48aca3b914f1eba5f348f799bf23be1654b3797ff319a2d34a4951f3b08666b488f907b0db247cc2de85b90b761a842d794b5134665ac8f985bb0b7252d483d95d2b2d726aca3b829b26526a4c7ae960932d6607c71151f3a0f647cc36c99411c46164c7738ef2a3e7447c83d91f323426a4c4d591d120e6574ad49d9ad30864ca4b51931ea34366b4c21911f26524a5c4d589a3029a1b6483d808f04d20c5c14e829b2f62) (q (ReplayFast.packedGroup 6 0x268cb068c4b05263344a19924d26523fe488f9ad113513ece7d990e518965c74926829319a250cabf9d7f3318d61be14a986eae275c4cc6355c7ab8e4b6a926d24d35753e3614a8f8cab6b56d4d15598fa49a663ab54c295249a5aa2962c295258950ceb139432ab0b571cac258df852a637a7fcd5b51ff13e5e9268f96ad37589cb4d597393521c2cc6359adb35a65ccc21541fa49a507aa45d48b223d5836b0699ac9f07571c7c155a5ab8e5692799cf33318d47168e2911ea65320c44d4585593521c2cc6350e5a49a4394c6399ad308626a488f829530aa4ca488d92af18424af4aea8c4b21e660ec962935d358255d48f99a5323923a6ca418f652b7e0a4c22d89a9318e36546c293c5207244128f9d24d21ca66b4c2182951352631cc2a932922364abc61092bd2baa312c879983b258a4d74d608d8523e60a4c9d151f3934647cc01893952b7e36549e291051eee542427791fea3e726a48f995cea78b493414a95c718424f14c6655cfa6ba0e444d498c7308656d4cd695cf056a4d74c2a96c32652629c14e8f5d1ce2587a957d5b513524d7495791f334554d7614999ad30864e8c4d1935d26524c7a9d1c9a9318e4e8c88f5319a23e26a4c63931933b16b06c2199ad26526b04b51931eb5836b04c91d11f135255d4c915ac1b18e66b4c219ac12eca3e144d18bc11a264bb4c2199ad32e6268a976cd9525da390cb5195352a124934c6389a9223e0a54ae38c4b30aa348c7f192dd258653f4bf18c211f8a6b44b39967b2cd94bb6cd6984326524c7ad60dac13086447c976920313460e8c08d8247352638fc01785bd22ca3a72d60d2ed2406268c08d9ac13526631c4d4911f052a610c23d89a32a1223c4a7e95d126de520caff8f5f1d3a3c0cb7690392d7a47940cd918ea5db610cc63924d2c4e0a54bd389a92b8e447ccd692031346344c5e091c535262f4c7cb950926522d3418b80771f663c04c7092ed18965f8cabb96a9184246cc85a941913526154c6354199a460a4ca0c986f2b4a349c7c5934b284e3654b048e1d32f9480ed609a9332455636c6389a93282563490198f8b247447cc2195b51352631cc9185af2a120a4c86694fd29063d7c23c954333e64fec04798cb10525d6c8a6868f26c56b0688f957513515826c2199ad13465824d605a93b35a610c99496a3263d56d6c6395b5135159ee92690e5335a4f14b3d960d18953f166258fc530753ecec218fb33359631e9268295335a571c6c398c718966a4c5e98f971fbe5c74b548293338a507cc1d917d19a20c5c03b8d1323e2400488f85af0b2655bc36c8f16a0036aec8008d95053a65f28f8d627335a0a54ae3924d1352447c14998c718966a4c5e98f971fbe5c74a0f983b338a655c68998df169a23c46c396a91f1a3e0c8f8917d19a2348cd5e8fe728664004c3795cd1b2a349cad2840f2a2a58e4c11958526025f0c88b5a93b52626aa7e2d24d17a63f8c96e97f7283e3f14b8d8b4d26ee3ddc87b4fdfa49a589ccd69843052a571c88f91c5318e312c1498cd117823f8c96e92c31fbe4b344d18d1322fa67149948d87309e26a4bd3950913566504820987f22c616f42dd85b9255e52d4ad1584fa1e6613cbd099ad3086493488f89a913564ca494b950917a6631c6258bc11fc6502cd5d57a1a0023654b04931ea8173f14b8d8b4d26ee3ddca4586df0d5e55d474d58c7b35a631ca0589a8b18f58344d1517db35a610c4d58da11b4645f41c4838b318e5e84a859a8b1895542eb1395c7249a447c4d48d87338a348c4d598c71346344c6d08da3071a232ca8591c517823f8c96e92c3052633447ef92cd32563e0c464838b17a65424bf29a49283e60ec8d19abb356e410436c91fb31c2388c7e192fd169a62ac8bb89acb5176a2c86297ccaf4366b4c2189ab1346046cbd092493302053410a806f2442529c89b80f724f5631e4d4911f335a610c4d595751b42368c1c5838d2816655cc63808f062e01dc803950101aa542447891090dc6438cd0751a393520a54ae396271a2667146d089ab1b460e34465950b05263344691986f1a4e56148d19514b2af447c4d4940b2aea5424cab9484b38b6714bd5960d33595eae4d499c52816268a7d9cfb32f55671688f99ad052a26a4a8499c50e3a553c83387f92ad61b8cd0b9a5323921a3cb69915d296e3b843f894833156269c478871d2b4e610c047962b2c0226acacf901f241e450cb8293f70ed6403c2c489a72c0226ac4788f071ee2450c19095a730861dacbeb87830b12450cb0089ab2b3e407c907871d11e21b4452890550da2567c80f87f71f3e46149469214a0ab4154acf901f251a20bc90a5055a0aa5e6cb2f88c51ef64e14848985b1e1d5f5ebeb89a3048e046c91a96011356268c08d901f3086269c478915d1f1e5264c69936f271e69348f25235a46a4672807d6bd201e481cacf89a7308666c48ae928d2f364154b1498d333864e149c789a30eae1d4c92e9606ac531b44b1498d526de268cb0686a8a40f481ca4c98d3271e1d4ca2f56d3b42e4724b69956b14a21b8c83393bf1c4a5424bd898432f4e26a44d587f9338a657494c833126da491abd8c9a3223e26a4bd89612b42f26a4cd6956b14a25424aa799c51356685c875920d255e3f0cc0b95c0aad766b44d49509338a26acab59ad7335a26a4bd398432ad6) (ReplayFast.packedGroup 3 0x14990e517a665045a69923178263847808f9732ae583462596a9283e60eccb995093582361466891c52632522c9948d231f1a3e0c6898ff931be3cccada8c21249a61bcb1392c0b0df61bcbf995a51a4e5614bd393af13515616ac29712b2474394c915957a1ca648c4d15941b282655c4d15941b2825a6c8e2994130aa663c68997eeb31f6b04ca09855238a43945e9998f1f2e5fdcb068c4b30764b148ec9ac7319266b4ae3569ba1ca2f4c7cb97f72c1a312cc1d969b05263342ca0d50932824104ada958d25ee447c4d48ed7318d4bde97b960d1345615687298551f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000080080002000000004000800089008000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000080080002000000004000800089008000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000080080002000000004000800089008000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 75, 84, 87, 91, 107, 122, 157, 175, 187, 205, 231, 234] 0x48000002000080080002000000004000800089008000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
