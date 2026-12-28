import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xdf5b736c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x144e82502)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x110e1a268)) (leaf 0x19e3346584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12e8ac)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14c8e8)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12ce52278)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x16625449883) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xeadce252)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1478de)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1388c0)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15224444809) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x105603262)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x154878)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x140850)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xe45c1380)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x149e8c516)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13683c)) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xffdf825e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1706d929e)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x133e604be)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae27c4b817) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xf25dd256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14a864)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x125643274)) (leaf 0x1ae35469893)) (.fork (leaf 0x19a2744888d) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x133836)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x18ff1862e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e675282)) (leaf 0x1ea39462865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xe25bd24e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xa212423809) (leaf 0x1448d8)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x113e2026a)) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1cc33837) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xfcdf23e2)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1696cb594)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x130e5a27a)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xee5d53a8)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x156ea6290)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12163b272)) (leaf 0x1a233c48851)) (.fork (leaf 0x15623c45883) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10960b264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x15687c)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13b66f4dc)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 52 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xe75c738c)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14d693524)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13783e)) (leaf 0x1de3446788f)) (.fork (leaf 0x20220438861) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x102dfe260)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x152874)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x136e6627e)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2744d88b) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x12d82a)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xb615429843) (leaf 0x14b866)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x128e4a276)) (leaf 0x1e635c69893)) (.fork (leaf 0x19e27c4780f) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10de14426)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x63e)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x141e7c4f6)) (leaf 0x1de39c63867)) (.fork (leaf 0x1822844e899) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(finish h)⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe05b9370)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x145e84506)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x111e1c268)) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xfbdf025c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x165ec4586)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13d8ca)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xecdd2254)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11f637270)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x106e06262)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1558fa)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x13a66d4d8)) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xe65c5250)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14c691520)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11762744c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x102a03) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1308b0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x173ee02a0)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722844c889) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xf45e1258)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15e6b5294)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x126e46274)) (leaf 0x1b635c698c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10ce12422)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x2b9)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x140e7a284)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4e891) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 29 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(start h 4 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xe35bf37c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x148e8a512)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x114e2226a)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xfedf625e)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x108159) (leaf 0x16ced229c)) (leaf 0x2023e470881))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x132e5e27c)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xf05d9256)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xc214427849) (leaf 0x159eac292)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12363f272)) (leaf 0x1a233448851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10a60d264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x15787e)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1418d2)) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1298a2)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14fe9828c)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11b62f26e)) (leaf 0x19e32c4784f)) (.fork (leaf 0x14624c41803) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x103e00260)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x153876)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x137e6827e)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xf85e925a)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xb215429815) (leaf 0x161ebc576)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13c848)) (leaf 0x1aa34c62855)) (.fork (leaf 0x1a224447889) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1348b8)) (leaf 0x1b234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x142e7e4fa)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14e29451883) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xdfdb836e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xce12423843) (leaf 0x145683504)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11161b268)) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21d432855) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xfb5ef25c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1656c3584)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12de54278)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16625c49883) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12a824)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15369f28e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11e635270)) (leaf 0x1a233c668c9)) (.fork (leaf 0x15226444809) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x105e04406)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1816fb2a8)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x139e6c280)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17a2744a81d) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 24 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1288a0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14be9028a)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1f63ac5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1005f93f0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1508f0)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1346614c0)) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22644b889) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12c8a8)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15deb4294)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x125e44274)) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744680d) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10c611266)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x2b5)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13f677282)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 22 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(start h 2 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xe2dbe37a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xb212422809) (leaf 0x148689510)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11462126a)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021e43a859) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12f8ae)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x14e8ec)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13e84c)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12b826)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x157ea8290)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12263d272)) (leaf 0x1c234466851)) (.fork (leaf 0x15626c45883) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x109e0c264)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1887092ac)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13be704de)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14227c4d897) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 43 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe7dc838e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1468dc)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11a62d26e)) (leaf 0x19e32c6384f)) (.fork (leaf 0x14622c41803) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1035ff260)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17a6ed2a4)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13766727e)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xf75e725a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1616bb574)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x129e4c276)) (leaf 0x1e636c698c3)) (.fork (leaf 0x11018f) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e615428)) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14267d4f8)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 30 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 57 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 50 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xe0dba372)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x107147) (leaf 0x146685508)) (leaf 0x1de3ac658ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1358ba)) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21dc39837) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xfc5f13e0)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x168eca29a)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x12fe5827a)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xeddd4254)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1488e0)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x139842)) (leaf 0x1a233c66851)) (.fork (leaf 0x13623445883) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1328b4)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1857032aa)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13ae6e4da)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 13 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 52 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xe6dc6250)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14ce92522)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1025fd260)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x176ee62a2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13f8ce)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf55e3258)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15eeb6294)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13b8c6)) (leaf 0x1b635c69893)) (.fork (leaf 0x13e2444788b) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10d613424)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x2bd)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14167b4f4)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1c22844f89d) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 15 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(start h 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xe3dc037e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14968b514)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11562326a)) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xff5f725e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14f8ee)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13365f4bc)) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae27c4b893) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf15db256)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15aeae292)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13a8c4)) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x18bf102ae)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13de74282)) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe9dcc252)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x150e9a28c)) (leaf 0x1de3ac6786f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11c63126e)) (leaf 0x1de33c4784f)) (.fork (leaf 0x18628c41803) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x131832)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x17def42a6)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13866927e)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422744d895) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf95eb25a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1626bd578)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12be50278)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x110619268)) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x144681286)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15629c51883) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 58 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xdfdb824c)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x145683286)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x110e1a432)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ea1d439835) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1656c3298)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12d653278)) (leaf 0x1b235c69897)) (.fork (leaf 0x1a625449883) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xeb5cf252)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x152e9e28e)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11de34270)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19224444809) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x105e04262)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1548f8)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1408d0)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x128820)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1458da)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1368bc)) (leaf 0x1a23346284d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xffdf83ee)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x150870)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13466127c)) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12c828)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe214427811) (leaf 0x15d6b3294)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x125643484)) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1338b6)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x2b3)) (leaf 0xf616c1d81b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13ee76282)) (leaf 0x1ea39452865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe2dbe24e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xa212422809) (leaf 0x148689288)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x113e2043e)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x12f82e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14e86c)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xeedd63aa)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1576a7290)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x121e3c272)) (leaf 0x1a233464851)) (.fork (leaf 0x19623c45883) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10960b414)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1568fc)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13be70280)) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 43 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 17 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xe7dc8250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14685c)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1378be)) (leaf 0x1de3446784f)) (.fork (leaf 0x12622c41803) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x102dfe3fa)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1528f4)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x136e664ca)) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4e89b) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12d8aa)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1616bb296)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12964b276)) (leaf 0x1e635c69853)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10e615266)) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x14267d284)) (leaf 0x1de39c53867)) (.fork (leaf 0x1c22844e899) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 50 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe0dba24c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x146685286)) (leaf 0x1de3b4758cb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x111e1c436)) (leaf 0x1d63346588b)) (.fork (leaf 0xea1942a835) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xfbdf03de)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14d86a)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xed5d3254)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x148860)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11fe38270)) (leaf 0x1a233c66891)) (.fork (leaf 0x11e23445883) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x107607262)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x184f022aa)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13ae6e280)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe65c5388)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14ce9228a)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x117e2826c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021f43d875) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x101dfc260)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x151872)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13f84e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22844c889) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf4de2258)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x15e6b5568)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13b846)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10f18d) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10d613266)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x2bb)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x14167b284)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1822844f89d) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(start h 5 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xe3dc024e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14968b288)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x114e22442)) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xfedf63ea)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x14f86e)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13365f27c)) (leaf 0x1c23646b859)) (.fork (leaf 0x16e27c4b893) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf0dda256)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe214427849) (leaf 0x15a6ad292)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x13a844)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1578fe)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13d673282)) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe95cb252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15069928c)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x11be3026e)) (leaf 0x1de37c6784f)) (.fork (leaf 0x18624c41803) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x103e003fe)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1538f6)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf8dea25a)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1626bd296)) (leaf 0x1fe3ec798eb))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13c8c8)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10fe18268)) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x143856)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16629451883) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe05b924c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x145e84286)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11161b434)) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21d42a835) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x165ec4298)) (leaf 0x1f63cc7587b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13d84a)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x12a8a4)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x153ea028e)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11ee36270)) (leaf 0x1c2344678cd)) (.fork (leaf 0x19226444809) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x106605262)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x181efc2a8)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a66d280)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xe5dc4250)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14c69128a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x11762726c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x130830)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1736df2a0)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x134e6227c)) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22644a889) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf3de0258)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15deb4566)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x126645274)) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744680d) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ce12266)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x2b7)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1428d4)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c4e899) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xe35bf24e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xb214424809) (leaf 0x148e8a288)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x114621440)) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021e42c839) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfe5f525e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x102159) (leaf 0x16c6d129c)) (leaf 0x2023f470881))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e8cc)) (leaf 0x1b235c6a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12b8a6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1498e2)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122e3e272)) (leaf 0x1e234466851)) (.fork (leaf 0x19626c45883) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x109e0c416)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x188f0a2ac)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x141852)) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 43 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x129822)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14f69728c)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x11ae2e26e)) (leaf 0x1be33c6584f)) (.fork (leaf 0x18622c41803) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17aeee2a4)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1376674cc)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2744d81b) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xf7de825a)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x161ebc296)) (leaf 0x1fa3ec798eb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12a64d276)) (leaf 0x1e636c69893)) (.fork (leaf 0x12223c46889) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x134838)) (leaf 0x1d232462889)) (.fork (leaf 0x1021c428831) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x142e7e284)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1c22844e891) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 57 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(inc h 20 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x12781e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x144858)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11361f26a)) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xfcdf225c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1696cb29a)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xee5d5254)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1566a5290)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1398c2)) (leaf 0x1a233c64851)) (.fork (leaf 0x19623445883) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x108e0a264)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x185703604)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13b66f280)) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 52 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xe75c7250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14d69328a)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x118e2a26c)) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1025fd3f8)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1776e72a2)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13666527e)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d893) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf5de4258)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x128649276)) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10de14266)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x2bf)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x141e7c284)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227c4e821) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xe45c124e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xb613425843) (leaf 0x149e8c288)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x115623444)) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xff5f73ec)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x16fed829e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x133e6027c)) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xf1ddc256)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc214427811) (leaf 0x15b6af292)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x124e42274)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10ae0e41a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x18c7112ae)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13de744e6)) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xea5cd252)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x14785e)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x138840)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13224444809) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1318b2)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x17e6f52a6)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1386694d0)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14c868)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16228448889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x110619430)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61ec39833) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x144e82286)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1662ac51883) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 58 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119c202840099571aac072819699532fec20284310801329e0b081c6994b13ac2c34ca38df2071a650c58d0e5e162a64fc63f193b05043544c9b8a9615145fa4c998cc61aca64bc5bd0b861afa64ac3130ce21aaa649c5930b2e2fd2648c075031d323e05e80bf17e532362ae856117e1322e35581970de6064a644c0750cce1aaa643c5410d5d321613a827117dd320e127825517e532065708af09887310c4ac4c7f9886255a63ecc4312a931ee621895298f3310c4a84c25984a21ba63bcc2510d931d6612886a98e730944344c71984a219a60acc1510c131be60a885e98db305442e4c6b982a216a634cc1510b1304e609884298cf304c4204c65982620fa631cc1310793186609883a98bf30dc4194c5d98421f8262dcc210fbd316661087dc98af30843ed4c55985a1efa613cc270f5d314e61387ac985330a43d04c1d98521e7a618c791186230743c14c5198621dfa627c6a506e53136350836898971a8c1054c498cc6311e27685f4988b25ac277896c988725345fe894e988304f43544c3f8c6e1aa402986ae987b1ab41198b17047530ee35384510e26113a5bcc7b70f7230661ca80710d61304e41b8bfb1071305642a885718471aa407984170d55307e42286eb108d306e4388873182f046c3544c2590c6300c4324c35904a208c37287fa987302bc4074c37986e207c4078c2b186e30bc610881f18721f443f087f3186e3084616881f1872208440388090ff61fbc3ef8c350f9d30ae3f286e10fcd30e640787c70dba1f2261bcc37187230843f18c2f0faa30ac3e28c270f6a309460b8c1b183e308c60a8c1315de2bb43a24c1398261d4a60acc150ec1308e611876a983f307c3bc4c1b98361e2260bcc170f31309661287a6987330846178c2d184e30a43fb87f90fce1f843e887d30f921f043d787a11872307460c87810f061df43b88b790edd30e63c883d90f1930de6108c2f185a202c40687fb18661fcc3f087d3186b1efc3db86d90f7130ce3fd87e50dbe1f9a618cc310eda2fdc3b74c3198321dc2610c7d718021f62617cc2d18561f0a616cc2d185e308460e8c190f261e543c687810f061df43b88b770edd30be61487a2985b309c3d84c2b985630a461287a49857309c3d94c298f362ffc3ce4c278f522fe43d54c25982e30843cb4c179836305c3c34c1b983e306c3bb4c1f9846307c3b44c23984630945768aeb0e8530966098750984730543af4c21982e30743c24c179836305c3ba4c1b983e306c3b34c1f983e30845758ae90e813086609874e983f30543ae4c1d982e30643b94c179836305c3b24c1b983630745748ae70e7d3076609874c983730543ad4c19982e1d8c60c8c1b15ca2b8c39d4c1b98261d2260ccc150ead305e60b8c1915ce2b9439e4c1998261d2a60bc759182b1a8c3aa4c138d3e1d1a608c0090e22002a607c0090e1e002a606c0090e1a002a605c0090e16002a604c0090e12002a603c0090dfa002a602c0050d9e001a601c0050d9a001a600c0050d96001a5ffc0050d92001a5fec0010d8e000a5fdc0010d8a000a5fcc0010d86000a5fbc0010d82000a5fac6a50d421aea5f9c6a30d3e1ae25f8c6a10d4a1ada5f7c69f0d461ad25f6c00b0d3a00225f5c00b0d3600225f4c00b0d3200225f3c00b0d2e00225f2c00b0d2a00225f1c68f00152f8633a800a97bf19cc0054bdd8b9e002a5edc4fb000d2f6627c800697af13dc0034bd589ea001a5e9c4f3000d2f462788006979f133c0014bcd899a000a5e5c4cb00052f262648002978f131c0054bc5898a002a5e1c4c300152f062158006977f10a40034bbd884e001a5ddc425000d2ee62118006976f10840034bb5883e001a5d9c41d000d2ec620d8006975f10640034bad87fe000a5d5c3fd00052ea61fd8002974f0fe40014ba5875a001a5d1c3ab000d2e861d48006973f0e9c0034b9d874a001a5cdc3a3000d2e661c58002972f0e240014b95870e000a5c9c38500052e461c18002971f0e040014b8d86fe001a5c5c37d000d2e261bd8006970f0de40034b8586ee001a5c1c35700052e061aa800296ff0d4c0014b7d86a2000a5bdc34f00052de61a6800296ef0d2c0014b75800e0d240024b73800e0d1c0024b71800e0d140024b6f800e0d0c0024b6d800e0d040024b6b800e0cfc0024b6980060cf40004b6780060cec0004b6580060ce40004b6380060cdc0004b6180060cd40004b5f80060ccc0004b5d80120cc40054b5b865e00225acc32d00112d5e195800896ab0c5c0044b53862a00225a8c2f700112d3e15f8008969b085c0024b4b842a00125a4c21300092d1e1088004968b083c0024b4383e600025a0c1f100012cfe0f78000967b07ac0044b3b8206001259cc10100092cde07f8004966b03f40024b3381f60012598c0f900092cbe07b8004965b03d40024b2b81120012594c08700092c9e0428004964b020c0024b2381020012590c07f00092c7e03e8004963b01ec0024b1b80c2001258cc05f00092c5e02e8004962b016c0024b1380b20012588c05700092c3e0148000961b009c0004b0b804a0002584c02300012c1e0028021000d2c16002801f000d2c0e002801d000d2c06002801b000d2bfe0028019000d2bf60028017000d2bee000801500052be6000801300052bde000801100052bd6000800f00052bce000800d0005) (ReplayFast.packedGroup 6 0x67c0c34ba182ca01925c8c50d0a222fc25edc2d105a62fca669c09701362fba699c5530ab22fd2670c65317612e6e1ef8b9b07b533c66418234976315ec3584cdb83360652667c18f03262cc467fc19d17e534261fa83f70d7d2c2e30386030c0218145fa83f107e61afa584ca7f0c122a02587c6210a0a1842651c1e30212328a586c45908ba1afa660c57719812e9e5d383210d652c562818bf0974f2e9c01786a700621ab40168b17162a00cc5ff8b0d161e2c245858bf70d520c9431286871a1234443558cff16162c34016802f0d4e1aa45fb8b09161e2ffc0198b15162e00c45d383251a12344435584b3095e1a1c356862515fe333c27f81e703c6336c1908bb119e20e6c6708d3299ff1abc65d8cbf048a0bcc277866519a218542fa8cff0bfa141c2828431184633645f88ccb06420ebc669839b03ce190c5ed848317222fd45d083d09a131a1c35386ad0c4a1aa468486a719ce1ab2684c6af197632fc12282f309de334468486150a0e14142188bf10642334c6628b8f071e2e443218bf50cca2f443558c2303ba332a669c3210d0e1aa42dd8cd30552308c2b986631996190c0ee846f0d5533a61da85a899b71aac2dd85af055215cc2e4839f19b52e9e01786a700621ab43128321174d2ebe2d0859d17e934be2828610974f173401786a700621ab40168b1500662ffc5868b0916162fdc3548ba70d52173401786a700621ab458a803315fe2c345848b0b17ee34bc5d784af09663444355832519d20c9c0f380b909fe2ef435684ff096612bc35485b319c60efc1e1839b07be34cc30b86110c7a18ec3198531087a11040a186bf19ba14ac611848f179a10b45ef864a977b3384699839b17612ebe69780310d5a2c540178b0d161200cc35486a7175e2ef468e8cf9175e1ab43538d1319ce327c27685f89a3b1aac67481e7073e33225d3c6af174e347425584b51a221aac192839f0cce0aec67b81e719c62ecc3568d1f0a0a161c5e48526976733645d9847c9a3b1aa45d78cf9177a34743548d130cc6077464e82f30bf53476355839f0cce11fc24081e719b2335c68e4ba78d5e1aa42e686a7174e12ac25a8d110d560e7c33383250d0e33dc0f38ba50ade333466c843108fa185461182f302852e9e35786a90b9a1a9c5d386a903ba327467782f3197a3344282843117e233341d7839d17462e7a5d3c6ab174e199c0f38c9d19de0bcc65e8cd1064e14142188cd91a5933de34386670d5232740e382f308e232f467b8642973f2e7c1e94ce18d5a13fc67085290a8e33743548d1f0c2e1844325863d0c7610f42208143198e308c2478bdf085934d6185827c993f1aa464f82ed18931bbc0a14d2f80621ab42e686a9005e1a9c58a803317fe2c345848b0b17ee34bc68886ab064a33a419381e7017233c46718bb09a5f17343538d2f189133c635684ff072e0e6c6788d3397e210c43084d3189261afa673c63719cd34be35486ad03ba33a2678ccf10d5934b666686429a5709143574d29915a230a693c8f7034223e2692c71707c9348e2c7871b0b1134865c78ba917e1347e3568bcd179e149a68ec4eb1a2d337632e8cdc99af1aa466586f119392ef65de86a6974f1aac1cf85cd174a1aac33386a70ade333466c8ba708f92e96355866717aa162c2c38bf5174a120c2758cd898931aac1cf86a71892130466b8d1d199a2e9e5d58ba69a3b1aac3338bd50b16161c5fa84e9174a33642414d1b880e100268cc3d707b20f4a68bc6630bed34565518c0b154933ce276866319e5344e35480f103ba332a688c4ab03ba330a650c5c51941343e323872b0c9534364f289f69a17292c6048a4c9a072af46814d0999f22ebc2fc4d0785ea0832682c6af05d609125e8cbd117b617e2606cc0d158d340e6068ac49a03180c30086be97b71ab45eb8bdb0a492f4e25583b307992f463568bd117a6149267fc665082617d25dcc67d0cbe12f43494bb78d4e11345db844a99f333e43534bbd977a2ee42244cfd886a1a1430a4baf975e1a9a66bc6ab19ae11b46574ceb8cc633aa67dc3af071933e65df8bbb089133de2188ccc99eb1abc175824699e733342c34b9f8cc632845ea8b9f17e933c65fa8c9b09fa134c2954cef8d520bac64e4c498d52332c64e8c230de218f46244ced94fe0b545404ceb89da161a606cac1181a2b0a5d8c6ad064a1aa4312868709fe079c29486170a6214bc66f4bb39766120a66dc6ab0cce32942c58bd519b5335e3558ccd0cce335a5d7cbaf17621122674c32519d20c843594ce9993a18f4673c62509fe3342672c47508e62fc2666c5711999338e1df83c307c1338635685490c4e14a266fc3db0e3a0f7266ec6610d7d336e66c8caf09062ecc5d28bf499b311bc2368bf099af11f42c3846f08da13a45f84cd5886a1852669c5bb0b5e0aa438386b30cc617d2668c6870c2d333e3548c9d199618f461186f118920c843594b97972e2fc25d3cba7089533362b78bf09997051c3544cc98d561214394847e998f151c2a486be998b0f2c38e83c8989713bc6254cc3896a329a5d1c66319422f545d18bf4998315d45f84cbf8d5e32ec3808244997b0c9c30a4cbb84921aba65cc1e3038d32de35384ab086a32d635383630c4a112a659c21d04322fba658c6a901e20ba46204bd58b0e2f542c54caf8d56199c23e4cad97f6)) (q (ReplayFast.packedGroup 6 0x38064f48dff93b637f64e28d61935e31166a9899898c725a46314c6b92ce31aa636c96518d935564b08c749aa731e46a98d5512be31144b74d559aaa25f26a9cd531315310e4978c4298ff24b463f4c7d925631f26abc92718f531e66fd8c791aae24946b089349aaf355c4a14dfb921e37e647d8df791ca37d64678df3918235664558c61912e31a660d888298e320a46a24c1b9a9e306c6388c691092209c6304c1b983621d26a7c81118ab1fa43fe4c578efa315a6a5c77b18ad32066408d4b18aa2b5a6a5cd4b15bd32066408d4f18aa2b526a7cd4b15b9345668a8aa11a9e2a6268acd15155131466288a9f1a9e2a5a628cd15154d307660e8d51149130766858a5498a7314c6a88a4698a7342c5294b7996f235445214b799a16293a631cc6316f231144bb4b799aaa2612631cd53132531ae6358c63188a25d2631cd55130531ae6a9899098db31b46358c4512e531ae6aa898098db354c4c74c7598ea31b4622897098db35544bf4c759aa62632621cc4318ea358449e4c759aae252a63fcc7f18ea358449d4c759aae252263ecc7d18ea358449c4c759aae251a63dcc7b18ea358449b4c759aae2512639cc7318ea31944268c6c98e7306c43c4d459a8a31cc6358c631095351660d887698af315c6a28b7918a630746288d5899e30474356811f167233c269dcc2d17222fc41b78d3a999f333c3554ba197f201d45d04df197f2019c0324def97f60b0c06a80ce97a32fe4046807500c9338e0cd80d919c62f42585cbf71a75346e5fd8d1a99bb33743594cdb8d56039466d4d098c02180c6848b0a9bdb2fec08a80ed019d2ee65fc8cfa998712ac6614c1198222ee265ec325197937ae0e68ca69bd3300c16980e70296036c0824de78d4e04b4374812e9bcb30040454de389061aaa6f0c47f0d55377e22986a69bbb09f43584ddb97fa1342605cc0b0c81376629f86ae9baf15f43584dd587421a8c03b4dd397fa07d2604cc090ba1374629686ac9b9f150c3574dcd97f6033a6e5c27b0d61372613f86b09b8f0a043584dc5850a1ac26e1c2830d6137065fc80649b7f08cc3564dbd97ee00aa6ddc1430d5136e611886ac9b6f300c0824db5827e1aa26d9c1330d4d36c609686a69b5f2ffc0314dad82521a9a6d5c1310d4d36a65fd84009b4f06443554da583261aaa603cc0703d9368e0ca86aa9b43090c3574d9f84761ab26cec2390d59366e11a86ac9b3311243534d9788a21a9a6cac44b0d4d364e29386ac981f303c3484d918a561ab26c7c24b0d5d363612086ae9b17191c3594d5d8c921aca6c4cc110d2530ae32186b2984f192c3594d798c8a1aca632cc651af220b441183ef104935e66bc8c27101e30ac613880f1af236246ae88010fd2315c6a28b7918a630746ac8c510ef61b443be4c2b8ff61ffc6158d5c9b131f9404a87e69b0f283c5d78a109b0b04ac3534d83814602845f74d8188b6324a6bfc0eb18812f4e1b18bd29afb1854398860e9ab335643c74c27984e205a6a6cd4d156d35ee6a68ab49af3309c40c4b7996f21eea6a2cd450f9535de31886149aeb14a43564d73814e05ac6a14d71830e1bb40c54d6f89be15fa6b6ca9b0c722a726b5c9c104ae270a6a1cbf904ea350a6b4c8f7090e23e26b3ca0f0b3228426b2c8f7091a23e26b1cc85055e0aa26b0c933186e24c26afc905120e23dc47c88eb0df6238a618c9c10a9a270a62fc47d0d5530e611b86ac9867188c69e4c21828a1aa267bc6af04360aec67b4c2f8b2a164435f4caf8d560e7c6574c2d886210dc5f84c3783c213043554c5b85760af41cf83da98bb0a342cc86b09827091c3574c15887210ec5f84c2581c210343534c1f9382099c4e14d5b9ab6307c6128c1518ce214c6098c5d18b630dc6168c2f184220cc41188350fca30cc61c87e7104a0ef43dc4c398f7e1f4c61c87e7104a0f543e44c398fc21f3c3ef87f5100e30e440d4c5b98b61fbc62f8c351005317662f8c3518ba201c40e8c371069307e60d887c9ab722444478d5b10fe307c4404d5b98ce213c6378c771853306c43d4c6798ce30a4613881d1ab631744044c299062309c40b880f105e20943738822984f356c40288031866357662c87ea9ab7316462d87f098b331646ad8d5d184e30a46ac8c309abb2de43de4d5b9a8a1f326accd590f160dc43c64d598d5e1aa43c680550f15355e49f8c07128135564bc8c0512f5354e4c38d53130e08944c44d538d5a354c4c3822d1311354e35785011311354651f85cd1481353e6a78a950c5a2a4a6a7c6ad1a9e2a4c3178a949a9f1a9c54982e5152935365598cf9156131565688c0f15a5352e56c8c1115b5317662d87f518ba351461787d098b7316c6a58b7918a9352e6a287ce9a93063c3554d4791ee06d447c4d458f8e0e843e44d4380d20192597c6a9027a2cbc0a04d4197ea30045f94d3f8d66195423186489a7b185439986109a770ec41ad83589a730ebc1d88bf09a6f13fc696c6210c252e7e136854d0d592e8e53f82d715012e96137826917e530f635682e518792f2635986430e6e192268fc1970d552ece5958b25030933de3578c8317e6012465f4c9f8d66198c3214d13889a1a9a67cc65706061aca68ec3df17362f7e1f48bf4979b058c0b28bee99bb194c3254ce38db606225dec6a701b2052c0984bd1833603640c54cc5860e) (q (ReplayFast.packedGroup 6 0x367a781c6a70816188c6ca4f0180aa0dc43574eff98062fd2711c5b30b721afa639cc57112a1aa435388811d2231cc44e88b09d773aec7114b7994ae3aec5bc4d0b9d76342a702cc571c09355e7378d5698db39bc6364df798ae39ec6fb891698d739bc6354e119cde3842614cc5718513bf662b8c72983739ec62b8c1a9c0f315c7034dfd9cf639bc62b8dfd13fd311662b8e6f1cf631126a9ce7b18ae39bc6a94d5998ae39ec6ac4df598ae39ec6fa4e019cf639bc62b8e009ac339ec62b8e6f1ac2277263dce7b18ae31ea6fccc571cf637e26a8ce7b18ae37dc4884c6998ae39ec6344c7198ae39ec6384c6f98ae39ec6374c6798ca319a6b6cd6d1aa134566b68d1498a335b46284e2794ae389a712ca571c49314e75d8c52983b3aec5188c1c9df7295c52d4ef994ae297277bc5b9181d37360778dcc9deb077c6f54ef3822a045c5f74ef18dc6071a767c6e31d9d3bbe69389049ddb186c30f86be9dd715942b38bf09b17194c6c54ddf8d4e377c38f8d129a8327046a089c29dd323dc0d988f89dcf1ab412a803d1b393b9610f822317dd3b8e359846b0cce30aa770c82507de208a76fc7e5076e1f9a76ecb0915053b6e2588d9498c339ec62b889518c13b663418c269daf094412986bc9dab17042d44ed39906081c6c74ed180d606740c54e8986163a22767c46308ca1aac0bb81dd038d3b366b589b5132a267a765c9cb139a35ac4ca8e3099db35b453c8ced1c5e34546288ec9981a3b1e6bd8d031d713b1660a860e9d8718947364ec1864e0c845e44ebf96d22d8466c83210d65356e27f86129d6f0bac17985071d7b188430b4c6598ae319475e88931a963adc6ad4ebd9852356a6a5ce9110fd315e4228c25108d39ee73d8c5706ca352a73dc6a71cf6315c1b38d4a9cf71ab46a5804318ad39be7378e7b0d593aee51a8ea514653ae65678c809d6f31cc7034dd79bae1ac25d3c047174e36f275ac11902361842651c091194532a65f8841519513ace02780351b793ac635986671b153abe1f583ed0d7d3ab65d380451b792ee61cd8bb89d5713b42ff4ea783f63a9a754c6a900a21aa417780f1022e3102753c2091ba53a9675285bb056a1ab2752c5b70d613a8e01c8dbc99bf0e7c66f4ea18d5a326c5fa84dd1ba12e7612e8bf297b3161c5ec858f173a2fd274fc6671d3b0e7c2c34ced95062a146768a7114e53a260378e889d37229c0ae88a89a8b23dc24888f8986b22546ff4c6f98de30d46a24e998446087c73e4e9793963a564cf89b49d27229c22b88a89d23229c0a988a89d1f0e745f84e8d91d63a2e46688d49d13037c0c14e8791ee125447c4e8581922fca741c6250c213a06115822717dd39fe0b9817517dd39f60b4816b17dd39ee4ad84e112b939e62c78b9d0b0d39de06380cd17e539d66d48bf09ce7281c50d4e71943628aa737c95b1cc62572727c0511c9d2f6635784e50b1e2f646e74b8b9b2a2e2c6cb4e6d985a1842735cc5d17e5328e0e88ca29cd323544754e6787ca1c6c1ef4dd799262fd426d8dd69ccb026404e8bee9cc7138c10086b09b4f369c3778da4998f326c2478cc69cc310cc2178bf09cbf0b0c1608bee9cbb2fbc5e680d3020e37325ebc5eb17ae179272dc43509493966302860717e9395e353814f007e379a624c6a91892327272ac30119f235e2729c4350c461862728c1f91ba5393e01a809d021636f2726c6ad00723912725cdad0dea3612724c14b029e2fca723c06f1bb9391635681ff05c236fa721c4350c4a34f2619c4351865390635986531af1331e6638489193538fe2748dda9c7b05c406981829c77298c53a4b7994b228dc5bc4e399426289271bc9eb140938d64f589fe9c67271c4ee4d539aa626c2718c99b136135564cd89b69aaf355c6aa4d4d91fa24426f9c8fd122d35666ac88e69bf723444734c7991a223b2630cc611185306e60d889e98eb221444f4c7b983622626ffc8851131380e7008e03142938066fe8e01140137f66fe8dff13d937f66b08dfd13bd35866228d61139131166a98c451365354e6a98c7b18ea31e44b14d539aa6267263dcdf918f637ec4944df99bee37e44894df79bea37dc47f4df59ab237d44744d599ab237cc4694d5998c235644624c6198d231844574c69983631a444d4c1b98e2306c4434c5595ea2bcc5fb804f196600aa6a0c26f0a9e15441348d4099f715c41c88bf908d20e7467d4d4f8d1a0dd262cc329052d31be6378c589a8b31bc4098d451a9e20aa638cc6f18e2315440a4d159a2a35326a8cd511a9938be53e8a889c5b29ec5444e2b94fa2a1a714ca7b150d389e52f8a6e9c4b297c5364e23945e3072710ca0d1441387e5058a209c3b283450f4e1b9416287a70cc9e513f1385e4de89d29c2b26fc4e94e13937e2752708cc63134d310e48e8c429c1f247c6214e0d91ea2422705c8f31211382647a890a98cf232c46e4d5b9ab622ea632cd5b117131664098c7098df31bc62c87ec98df1fa44004c819592320263bcac91599381e70388a29853381c4504d5b9c0e356c4524c7398e62222703ce07185231dc6378c6518ce2142703cc7311193816639888a99032b2c6404c0d957e30326a6caaf1a9935ee5568d7a9a2b2a4468a4d51951e3452628ca8d18a1307651e8c1c98a728ec6294d0b9472342c6a88a449a17342c5284e0393fa) (ReplayFast.packedGroup 6 0x3fdc6064d039fee340a80bcff513c140567f588c8a0273fac46350119fea278a76ac50f1da9349669283e09d931abc2e4836f1bb1315627685fc9b072fbc6c1803918a9358601c8dbc9dab16b434583bb1da931167f58ff51dbe31147198ff91ac134567fb8d151d91403e69388e0a01b240c4668dfa9f6740247d9500b8c4610d430850098ca601bc358500783561af26f9cdf318f940162398fa09b731c0c6dc500381ae3ed2800c6231f953ffe31086109ffb2ca458c8f369ff71ab41708db89ff326ac71d89ac9fef2ae43378aba9feb275c7fa89d70ac627627fac6b104ee27626afc8f11abd3fce35986851ab93fc61e7871507a53fbe0d981af17e53fb608786a89fd722f40b788be9ddf1aac47188ef1ddd31c676f8c6d1fd21fec6384fe985623f5a7f3c03f04aa30e27f2c3270642309a7f1cf2114ed3f866718fd89733139c5cc4fdf9c623f766a68d569fb70d9402186a69fb333fc5f9806d03153f5e15d80930551376e5f88f2d1bb53cfe2b9856b0abe3cfc1544fd599fe347a7e9cedf18e13f4677d89b897332e645c985889f9f14142858bf09f9b320c0d48ed698e33b846384fcb8c2a1cd43094fc98dc60aa27e3cc2501be17925d2c9c1174a270a7e2cc7d1202245277fc9c11dfe270a653c1cb194d37160b08ef0964b37745928dc49bdf03bc6f74d0b9f3a342c62b8e6f1cf6380c5144c7d9f3a31f26abcf9d1aad31fe7ce8c7e9c1f3e747074c439f3a310a622cf9d1889354e7ce8d529ac33e746b04eaf8c9e3aba7e1ccf9184d3e7e3168f9f0d593f0615986b09f7f18dc30b4dbd814601346de4c95992a311a7dec5b506c60f2a7ddc0df039639f403481829f731acc344856b18553ede1d984a909493a2e4828d5f1ad23a2a7dac30b03053ece67c86550305375e453845b11512dce4e0855113852e764e089c3183e2e72788c6531e212dbe5b78b731bad3ec66028bf49f5f066c0c44f4d80e63d3267ac6af190633d27d6c19f03321af27d5c6af1b1e1b546094fa988ce11a45f84d33938234cc4e14fa78d5e0bbc0298d8c9f4b10546d44fa39ee20b6c30a4fa18d6615cc6154f9f85ca188c3534cb18d52077408c8cb09f3b248c7b789209c0f381c44a889c9ee33dc431b86ae971b2e345fa4f9b99f2194c6e34bad972a2eb45f84dd3840a374a7ccc5e70e5a17aa7cbc6af00a60aec6c64f9582a2053435e4de597e633fc0368b1d96463d3c58e8de49f27185c391860e9f2319ac6c44f8f89760ecc1f04e5b8d0a12ec1d98e5a9f1b1a1460a84bb1f170ecc2524f898ade32927c3cc3f18813e1603781829f07324c5fa84e70b1d2c2e5b18b0a99bf172466f4f8183121b6c0c54f7f80da2fca585cc2d16153df647b81af11f13dee3588dc30db637127bcc5130a2a3362704c6531c4d39b63118e6c9c1b383470488f711f223bc47186fb11c13dde28a86109c4f1acc6bc8729184d37b606b8dec98db203c76f8c6e9df327044e18d6b0aae1ab275dcebb1df1307660e8ef898fb31f46364c29985222d2703ce07116d3be677c8e269eeb3be45354c639a16284c5144c6b98d639bc63189a89ee731ac4d24efb98d6268a685cd0b1df5314e5168c529ee30bcc3544f6f83ae12d43534f6d8d6605bc7844ea7844e09c47534e478d620c2c7234f1b99f23c6a76cced90d653ace0478eb29ed70b047534f69876612dc1f583de9e4b15bc71f4ca996d232a277fc54f174a154477f4ba394fe2a045d18f2498eb381463a4f678a2a144c5f84f658cc6309a7b1c4df0c42364a6c5c6b30abe198c6c54f619456314a7afc0511b793d7639a8c2a9eb33d643594f5b8ca6309a7acc55f0cb2118c7584f57813e02b2590c6a706b63c0a5cfc1cd030d37060538dc099532d945b084611951389675d8e249e873d0c5cf86bc9e933d246b386b09e033c043544b1d963a2c840c34f55942e3d4e77d8a271a15369e5828afd0d5633fc0398da69ea3229c0af88a89e9f2c94595818696472c8c59381869e9b2c1457e86ab03be333a7a5c3cf0e260f426c0c8a711523a4c6c04f49941e0a4c5084edd9cc617a275cca6114ca29e47178d6d181a3ae46818d7b1dba3142738ca071ce2314a5cfc9c1173e270a7a3c9ad0a7626aa7a2c4d91bb53d0e4e189c104c209ac763c6af18621ab271dc9c10e0a270a5cfcb9f04ca1aba71cce3916f133b65338a7919da38bc5308d6d1c7630345428c511d8d2c562848b149e3f1aa408c8f1e9e8310e43074dab8d4e36cc3698daa9e7f0ab43584c478c6e311a79ec11102262fba79dc22d044a1abc28086ac9e731a9c1b184b51b293cde5a68bf29e6b1aac4708d691e6723ac4804edb8d4e0d8c76d4f318cce1aaa797c5131bb533fe0cd8cfe9e5b15a42b68bf09abf241c6af88e111d53cae0b08cc499bb198c66e4f2997de334c6de4f279a8a3a1c5fa4f2585b21af261cc6ad18721bfc6cd4f23811a023c5f74f219df229a278fc2eb18813c6e3298f1a9e3b1bfc6e34e639cc613843564f1b8d620acc0378dc698bf12ec62f4f198bce1c7c2f64f1789d6376a78ac0d303aa060a789c1e918813c46331864c9e1f01b46e34b9797062f3c5cb4f0d93561abc4e589cd1862265c7184f0b8d5a010416f8dbe9e1319946154bdf87ce2f7a6c2cd85166636c2783c3df0e320f8a59ac183166a061a782c6ad03fa)))) (q (q (ReplayFast.packedGroup 6 0x1aa474d908ca0ab1aac5f78bcd01de368a784c6b308d63c226f9c46b1855403e35986830ad6327a674c5af0ad633a27dcc6b30cc63ee26fbc14f009631226fac31b063e1af279ac2731f4134a67e98e05113a41246ff8d291e6a23346fa8df7201e37ca67bcafd15fe2c0467b4f459f9e3d145f84c8d991a4152813ca71204d427e6958b471b1931f671a8c7ca13b12ec2358f8aa137343470d5099859a29c284bc4070bc93f3612782551f994256103824f0499424e0728bf2983f3e54610503399fe097c7d64fcda1023f3282ed04320ba40cc60f8b791fb9424627784ed1f2d423e1cf86aa9ca73d9c7294b1d99fe2c745f94f8b89563e2a846c15717e532460f48c909f073a4c6eb8f82a117012c69550898c461792843c0c501962fca66ec6b30abe33727adcf5b0d652cde59b8180a10b187430c508383463b5a68aca171a2942060d881ad17e5352635581e91a9141fe61a8d4b209137863458f670b512c760358b1c97832ed45e08de0a0fb2d2c67f507b89de13b46094cf589de33d26a4c6ab062203c46a44f3391aa3ccc8144c3598ea30d4809507982aa05645f9507786461a143595075920231fa839cf9f207941c62fe87210bf141be0d38db69ceb103c2018e749bc70e7c6f1506d9e9e2fca835c6b308d619947f95067939e40426acc7fb101e35647709066a0d313fc75e50679fba35a46a850659f3e17925d5ccd9175632ba831cc31132d3b063328ec099031abc4d68d6b209934b67e78d2c9e4f3c9c5ff8b78981b30346405061942e314a6e2c1dd1b89417e7b989b89e1b3c34699505d935a1abc4d09007136a26546b59042992b100c6d44c558cc631527efcd291bf63f7a5d8c3931761347e6378dfe9aaf273c80a4d0193f638d270cc30100de061a635cc371de13ede22f8fb69e6b233446a8c791e69401e6aa9043202e30c44d68e309aa323346fa8fdd201e354263ece3918c631f27e6cfcd034e3b5a71fc4391c7e30526a3c8f711f2351c8034bb996ce2d7c5dc4fbb95f22bcc7dd4e5b8956396a6f6c2c302d237b2707ce0f18d5310e6218c6a9c23383c7084c7798863842606cc0d18ed40468088e1896df40444fa5015a02227ca614cc292029381e703901498ff246c63f50139166404a737ce6f0d613f9e7f386aca00b40143594b7596ea2dba585cb5f16153e8e7cf8fa29d4f0b047534c4f9e02313a5d6cb8117592f460338bd098bf1aac1cf8c5e9a1334246048d009ac3088c6b04ba180d22e8282bd0571ea535466a88d569b4b369468f8c231929416e10d87071fd135860858d60a0b324046f95057942e34764fd8a0298fb3dd47fb4f118d0a3c426fbcdf718f937160e58dc49d931abc2768ec89a172f7c6858d1ca0ab3f3c6508bf0992734a463c4b7196e2324a674c6830a0e171467450539e763d9c7e44c7398e6404a80bc9cd202d2d4e31084391f9e40f25abcb5716a61af2828c2ad0551413e7728ea29e1b300c5ce4d4d9a9a355a7fdc03f1ff534567b08f53183a3dd471490269c5f29dc7178b091a29328e7ba8a769a9b38cc6a64d03932e1ab435789ad1ad640825b9c9c113862dcc6814b8997120f2a636cc6d1fa6328c3fd503f91021a9c35488951d2240fa71dd0171c763c32826c9b520853cd679a8d2712013ace6368fd31d661fea653c1dd194d412e48c8c7e9e6f305430a4b1b96363cda824c8b12025411e7cf8614a08b093c7824e099c121aca806d00d1aad410e4e59016a0831acc3328cd9179140fe6ff8d289deb024477a503d8c261c9430b4d3789fe34da81dc1850dd2061a81ccd2911ad38ce6948dfa9df327044e18ef90aaa1afa7efcfdf1c653bfe7188eff1c6540de4d089b4a06b272c80b89eea067270412e89c29d973b2c80b4e6f8ca639ba818c6a7039604246d5502f85c61af2816cb79180a3c9a806c8e10d561fec4078d591dc235446a68d6911993cd646b88e11e6a23ac806502b8ca61932814c91518f935663fd880f1dc23562813ca771a2b2a0c6288d149b3f367c3564e979d2e405a6cfcd9f0da636726fccdf91aad35d61b08d749a6f34dc31b87251d7934de31b8d369d0b030c7425025831a332a6a7cd4f06d5354e6a98c451c66408e6b58994a04338c47194ca189aa3c5a649cb6b19260e646504ec997223b225dcccd91771407e2e4839f07c140760398bf2a03705b40b08f6d0d5534ee69d8bf09cb711ac72d4d3b97ee34ea80cc6a706c618945db4e03980239625c4cb89079d3a5e4d686af0d5a265c6b58e969c7f2e4426c8e3e9b2716d426f8d9298af2ca45f94f118abe3c42765c9ad0d5e26844da8eca9b13172c6c44ed58ab63b5273dc393177139be26f8bb096f323dc7f788f89a171c6c1f24edf80e6347a5facc0117e93fae0748db699db354c7194c878d5e321c38b8dce9a07153c5fa4d7b9af6340a7fbcff719d93fd67fa8feb1dbe342a7cecff51dbe3fac7ce8b791cde39ec62b8e0314493ae67fb8eb898c33fac76f8c609c673fd47194df79dbe3fac6fb4e199fea3862686cff51a19306e76f8c1a9bfb3fd476f8feb1f3a37f26a9cedf1fd6354a6accedf1fd635626facedf1fd637d2700cff51fd63b7c7ce8e0098f73b7c63d4df99dbe3fac6fc4d519dbe3fac6a84c699dbe31a2637cedf18dd34a67f58d2898cf3fac6334c659fd6319446588de981b) (ReplayFast.packedGroup 6 0x225444e90491f8622a2737cc351fa61fec1e383c51cdd2f865f08c3518de203c7e987fb01263bf4354889518e607a444e8d112092046460b8117022a229c45490ed02c20c7c18d813b026e04e40af8445064e0a8c152829f17a22fbc7e18d3d0b4e169428386af1f2e34ac35690c1040640cc6418e9f1dbd3f0e222843d0c212f863418c351fa61fec35583c1078e0c842b58be11ef2199c7ae4be18b8a16a2750c4b1095623344868d759d16412a64dc50521653a1e67c830120d5331e57e8b051bc944ce89986a89a63129c25686be9c2b33e432a86530d6233fc6f28b2d0311376e2758ddaa1cf439c7354ddf8d4e0d6c6ef5115a22a283a709ce131c2a3fe44dc4dff9fa637fa5f2c5490a8e2f946988cc69a8b1ab46a28e87193635d47504f138d5203c47894bdd913a41225f1cbe317ba2f8435f4e1980de061c70c8fc2a29323bc482504d9e763f9a618c6af135630c482651438d0a450a8a3cc151f9e3ffa730ce61213945166eb8bf4a0171a148055143982a44428a0c685093a11d42399110a27f23346938df8a27b038c6654ef7895a19e477b4d29912a1aa435388811a5144ee2358d5ca27333e48048ddc99ab188c66a5137984a17a289acf7105d633f2899c0e502963082898c04b029e0522897d0f50d653d367a686aaa25b1abc1048fa6a25344a43544d959b2a1a9a6e7c6850d652e1e5c38dcea257104c30385f6a2530bbc62050a59e76087c11790a4a24f1a147ff4c95882232526c9c35d1b253cb60a984570d4d2c565f88b151e593c7e7808c231e3d3b4e3578c8305de422c7695125960e2c0c35380d91c9240c25decf9f0c462ef26c9cd930d592c4e7b88b12a19f433c7ca86bd02be30ea72bcf9f0c46395a885c24f2215448e7768d76a24344340c58b31167230826dfcf9f218a36fa607c6890c3e12b42d88651181d3ee635984731f71447e3598475201d44761f685bf07c1446e2058454a23307f46cf4d898cd212f431a8d88a22f43fc3594f879ee23e1a655c19b1955445685a8a10a227093c12a8de49a533a446945111972243da7d7c0dd1f5d363e357821b1b1d3e2e21a8f8a9db718ac2058edaa20f1894883510f8d620c141478dcaa21b2ccc5968c20a1ab1aa40a790d49b2b0d8c6ca50cda19a424a7b1c35d1ec53e3e2e6839f1f1d373606b8dcca21707f46ce5109859e29c2883c5071eed3d7e04d80371ebd30863548c210dae332a7bbc4350d161842652c39f0cda32927e5cfcb0a26185a7e5cc2d1f952fd67498bf51d35330634185750aee33046168f76a20b15ac87a5103982e10d435481dd038d44066c38bff1cd53cb679690b2a1ff19546bc50fd99f20be46ae50fb9fda3dc46fb50f9894612746bc4ed39da62fca62ac63718a9423e61b81dd211e0f6a87bc6370c1d2d8e5b18b5f1d8b18dc76250f58cc643bc3938c2aa1e7073473e81c6a1e33d4c680cd0114313c7603781831f660c04613502b8cce157c8154c2f985e42d478e4dd18c6e1aba6c8c6ad1b2237427edcfdb0d593a260ea8e889d5b3ab45f7508d8d66333464f4ed182c2073476850d1861643426d2cd271d0e1aaa675c3a119d530a661488a71c0e3bf4440887f0dee22a2626c6ad1fb63132849d0930d51394e3458e529917322c6d24f8d88d63e32782cf050d593d7e57b8f5ea0bb417435750d396d2434a764cb5f1d912f965f2908c9bef37dc35450a78452429a6e4c6371b9141ce16e90729f6f12ec7db504785ba411a650c55d194135e63598d5d0e7235e2687cd0f0d65430679d90c09c9f08ac7274bd182ca2f42797c5751e5d39ae7358a0e9c9b1ab41568e4ca1df3d943594b0196022bf474d50ed960e2c0c74d4c118b8e18d460850eb99f219548048f14a1d3338c6f24e4b9c961a9a670ce6303f233843584c5398a6285c50c8d6713ce38d286bd0d70d6137ce6f986b29d3b19b474e50e79806361a757c6511d5d43967b886149b1f320c65dc6af19761b5c6c750e38d6201bc6ee8dc7166a2d2c58e50e18d6201bc85b8ddca1bf054c61050d38d4e30b431290d2a1bb0c9454550db88b6344a6dbc19b029636da6f4c19b1bd139ae5088f491cd53c1635881fd1e0a2d365a68f7aa1b31ac40ff8e46a1af07e46ee50d580963272869c4051db539d62b8856f1cea3332868c06d0309364638a8d90a19f05340ad8c3aa19b2fcc724815d18753c3e3588307051e3c3a764c6af0c6e3b22849cc491842012c8494b1398422c4c62050cb8dea36d2864c2af1fad431e6118c40a18b188c31086a700821ab26d0c6af05de014c6d08fa69fab3f5435550c38d661a242b58ee2a18313bc29a8d8c9f9b320c7e690bf80da40ea741c4351d0542f668e8a1ca1771a0c85cc6370a1e3e4a85bccf906023572671c1610396338a5ddc16d06022cd25dfcbbf177630ea85ac59b0b3e1afa7fdc6ad04aa3fea859c4d71e2d3e766fe8e391f3a42c66b389e699d7170467550af94323d4a652c5c5194942b612c8fac9f0b07547c250ab8d5204341758df6a153074c0c44dc98d5e3dc461f8d8d1b431c0c6d04f5f9de63d7a60fc6a90212307a78ec6b11e3a372283fce050d52225444e907e9d17235477788f11d15400660b900097b72f6c7f5cbf319fe3faa853cf3b043642967ff86aca1470d8c3158454a143188c308508d8916331a74dc8a71152)) (q (ReplayFast.packedGroup 6 0x2d865b08ec8a1a72d9486950f587de3d5a6bace0d1aea310a77ac6250d06141c308505ba0b6220477e8e071dea416c4408efd1c0e43d47088eef21ea41dc63b4eef919a23646398e8a9deb3bd47088eef11023bf47038c7311b541de486907708be0c8487f86b2a1eb416c4408efd1c0e31cc87a505ba0b62254614505b98ca416c6918f8b119a35a463b8fb712193e2e77a8c77121a3e2c1928c32a0b723647068c771c22243464483211cb61aca882c511220936f61118dbc9f2f31bc7024f8b86421aca61ac6b1190a43627dbc43520ee3eda619c685186535a60e688cd1a4643d46b48161186a117c25d90771f1530d61928c350122440c3118f96986b05840e6880f18de30d4354887f03ba0424778510586de2c2a7cbc3271a79348e3578d231dfa381c6328f97220a416c35791051f2e348c77e8e07064240fc3598465043630d4638857320ee327a81fd0f511b638446af8eef11ae40fc35984650436333c638503fa07e10d435986851f6d416e46688d91c1a38447458c3518de203c82d86b31912396c6394c898d56238c6939148a20b348c77e8e07220a3e5c6918efd1c0e319464488cd11b238347088e8b06421acc72d8c72a20b1aac4718ef51a4e384448288ef11b22334190910499130c848824f979a463bf47038c650d5e3e5c4868c7721ea3bd47068c3511b231bc466880f19121abc10d8c6f101e1aa408a8f5906421acc231900e9a471abc10d8d229deb238c3558c651a4e382a87acc6511b63832691cd2321ea1a1444084351dea38147038c6520fe236c7068e111dde3a2c7db88cc968733347714ccf8d0a199c7d0507f9dea41fa784c6851e1143d619086b29a473bd47028e0710fe243463b8d690d5204246e24ef586423bd2647cc8f01593bd677a8d2318de203c44086b3112a30a46328c891cb61aac4718d271c16384448288ef11b22334882c6b30d064412644c90d191231da77ac895185231943578c6f101e31c482d86b30ae60c9c691887f03a2220477a8e5b0d56238c6938e0b1c22241447788d921ea233277ac091121a3bd463b8d691852224c80d8cb8991302446b481df1bd5348e43f81090d513d66638905b190a3d643584f9795e608747af86a89f8730a44668c6511b238326b4c8e10d5631947058e0d1ad2233446c4ccb820e03ac6654d818c6e3af25d0c275174133862868f16987f30fc7b886a91b6a1bd47c34bd98c1a3c5a5c3cb8717b138ee80490eb1f822fba741ce830d59376617e82a89cdf3df48804f859f0a075406c8bf3191e39ba78ac06f1e2935c65828afd039a33fc03581611ae1432e35482ef01e23c4c0f48053219534064f38e371a012e1e5c38dd89903320471d90429f6b01bc7da4e318ae61aca80bd043202e3fe4718502d9602375c81650d98d620acc86c4fc19f82435a789c6a900a60bbc7894def8d6615c47714e7b88de39ea605c601181534d635880691a693c662038f1909ae2fc2677c05319dd39fe73f8def17dd2f460378cc49d67199c5e4ccd918553cc67988bc8a247129c8918d3096af37746e18b4f16ad3b7e79d85a7055131b624881a10d5530ee353862318753b068658c40968f26b43578e131c2e408c77d4d8d9ee218dc61f8c491b1a1aa46958b471c9136b62878fbe99e333c46d64be18d522f84440887f09563b043598c6d20fd3b065f08881095621fc0848ec11dbe1a0c2b585c5076a199c75985a906423de46154ec19b8a1aaa759c3c70ff63f4c83f4bf584b642b276fcedf101e31bc83f4edf9dbe1abc15d8be1014a21fc5fa81bf02d605a47408eb317ea0584355816f06423b043594eb38d6241fc7e98eb31ac61fea5facbe1110212ac052887f1ede2dd43544edf97c2220443f844708860c941938d3c97c32f8419086b29cdf00ec0564be1986a31bc4078fd30ff62f8473785730ade15c42af86b118e630b476f8e6f0ae215bc6398efd064a30b444a889d209222a422283271a793b7e35790c9064e429a737c3251cde30d4637880f1fa61fec0498efd1ede0c9c76f8bf518e61aa40f18cb902363bcc5e88ce11dbe30d4637880f1fa61fec6398e6f1dfa1aa40498f6f17ea32e47798115022e046c1938be11ae602dc6b18f3b112a227482488a9088a1842670cce10d62229c4548b011b0204e42228fc31a7a3cec3578f97057643046958d23168e19bc3338c89199d338682488951139378e3338de297eb12ac6394edf85fe05bc19381610d56199c6154e6f9cde31ca5bac109197139be7378be1186a31bc4078fd30ff6024c1e383c51dfa3dbc25586a9064a2dd4193901a96eb32e45ba8327182e089c76f86ae96eb1aa43568afb15ee024c65c8325182e2f441938895113a41246eb8edf0d5e3e5c15d82031ac62dd45fa4edf8d5a189469e4e6f864a3bf461a8fd30ff60f141e38be11cde31cc3548c6f101e024c7b784ab1dbe32e45e882b1043e0c9c6708bfd168630d4637880f1fa61fec0498c731dbe0c9c2558f6f01720aec0e386af182e452a5a1c2a9168645345dc86ab220636fc6e48614a29b30b48a58f9697a304ec44a8bd0a2973bf469e84451152412444a889c9dbf0c9c80d512d8d5e0aec8964bd1914e2f72737c21f186a3f4c3fd82b115f62bdc5f08c6f101e024c77e8f6f1cde32140378d63064e0c9463880b30d5e3d5c27f80410d4e) (q (ReplayFast.packedGroup 6 0x2a2c61d8c7d086210dc666866318fa10d41938437064242cc5e486ab0d521b8c80d8c1703ba37ac8818f6f185a30ac7f28bad171e3fc431a86311d5d30ee30b85050a0e3f3c5118bf9199a406c5e490770d56238c644889d03ba349c881904b1bd63dbc7078b4718760d8c80988d511d63f1482f89fb211a2eb45c78fbd0796279c28f85191a1a26544e1899f1aae26d450390431c4227bc85e8a031ec230747178f53142e34045078a111e92408462e8f189c5f1aa40ee8f751c5e3ae45388ea71bda425a820c6b1208210d421884371dd6406c60b86a903ba440c6f58f6f191a10c421b8b6707263ef45d6908ca0831aac820850519413c667ee8e9b1c65425e7548bee979319945e450b398fa18342188437199a42ca61dc7fb16b13ce66498fc52052437e6938ec89aef3d4c8808a16965f1aa402981e3165d391e1578e469deb21fc67188e0a0ef3bf47cb8e0510fe203c3fd81d516e92d666ff887f03962dd463dc80f18f5434e66690ee98f73b8463d4ca9a092352c6374e2f9eea38ba897cc7d064210c421b8327199a44ba63ec625064e1aa467386af20661844697850b18fa3ea4190908d19521aac0ee90d298fb339c3578c7d0576203c15b8b5905360a742e686e313f6198c83b89e70d62189419386150c6a18442858f3b1dea288c6978d770d5240cc44a8c65135a2a2c4668c291c1a437c0b78cd919ca1aac4718c89121a3bbc69383210636412c43f8aab1c1e2d1c6378d0d11aa23ac7e2905f1dc23ce4358850b0c4a33e418586db21de33342b884071876425c78c8cb5178a398c28b851d096634246e14f399e72306403780690ff637ec7ee89a11d9626d45b789ef140e42f45018e211ec230746ca84b3095e344488a8ef3142e3d4c5848f751d7238ac7b590269b2b0d8c3548ce519b21aac7778321064e18946ca8ba9199a34e46138eaf07a53ce61b186a903ba1ac435786251bba371c5a58f39184a060c0c28bb31ede06dc7d68d1302be424a79ccb4b0d521abc3128cb51e7212cc2578cc5198e2cd40c390b5219e2fcc856829500960a646098db51a0e2cfc0788c4aa1bf0c9c33190fd0c4a225463288cd1852383467386af18fa0aec407829b053a27ec83b89e70c2a18d4308850b1dea288c6bb86a9135a2a2c77083211556423486f83270c4a18442858321211a101c7d250df8d56238c6448d2702c2437c7b784ab096612bc5f08ea1121a3bbc88a88d51c1e2d1c43f88eb1a1a347c7e28e1b20be101c6d485ef0be62a045388d15119a38cc6fd8b0121c61fea68acfdd13423b2c4da8b6f13de281c85e8a031a29437e35586a903ba0c9c35786252066101c86f50ff9c66352c6fd50d3880a12c486f4d09a16a342286fc3630d52189465a84551b52308c86f4c7d8c4a0c9c308850b1a5e31f43558cd9064242342038fa498fb0c9c31286a91a5e1844285836319ce1abc8198c7d1f5212c40ee8321211a434c656840521fd31f6312832720ee1ac43088f3b1dea1b8c3318c7d1e6a0aa469786a91df23a942858dd90c2a18d46bb8321211a2f4c2038d949df341dc35883270c4a184479d8ef50dc6198c63e8f3505520ab44ca889518ca23346148e0d0d5234bc2858dd90ff6381444e89fb13ce185431a8a231aee339c3579033135a2a2c7b784ab096612bc688890d1dde44540df832118ee21fc5558d79211a37fc80988d51d422d1c7e88d0d1c363be447184071f493be669389ad11d63f144cf8ef9136a3aec80a8e7098fb1894193889518ca23346148e0d1a4e1aa477a8d2f0c223cec28590770d62198c3718dd90ff6381444e836313f6279c30a8635144635dc67386af206626b4545816f19b233944718c89121a3bbc8258321063e0c6c0ee887f1c1e2d1c5558dff1a1a404c46a88eb1f8a417c63e850b06c6198c312857304e209d46138ef31a22365480c8d131a422ea47e78b9507963fc45e38be317322f7a63ec2a91d4a0ab41558995133e26d480a8a071c4231f47b784b3095e330c88a8a1b1ec2307477c90ef199a2ea47fb88a7160243b48678139060e427c6f24ff79c663f7482e89ef1406285c7a98f751fee3ae471c830b1f5e38d46638b9d204131f62858d951a422ea41e58b951f9d3be669388cd19f2331c77c8e33114e3a6c09c909e9df326b44cf89b5202a281c50d8f610d5e3f7482e89ef0c9e280c77c8a17204231f26ecc2af055237642b9827104ea3cd4759816f19ca1aac0e681dd1de63bc25e9ceef19ca2f4c7578ff2a1ff308c22a90df8212437a83bc321064e3372777c1091b8940ce7b882eb0c2942b6856826319fd42b685690329d9323847194e978d56238c69388eb20e931be6379013112a347a6bacc671ae9306e7cb8c1aa02b274480a4b6f93a22dba808c9d12021384e4e78b6e9ee73dcc7094f999ee626ea77dcefb1c2539fe77d89ba98ff240c63f5029920640a2614cc2911b131966148c649c0f381c46c4c799c0e3192630cc6118f137ee6308dfa98eb318446b4fd39fa631d2702cfd31c0931be6378c749d673acc3594f3d9e7a39fa78ccf191f3133be67786a89ecb3d943594cc79606331a655ccab0d5544e632991389b9b058c6e65045a08a1ab27c7c2bb1f1d423e0f1908e9ebf08747af4fa588da3e9282ed05d1d2d3c2678486b2974302845d04e7b8ace39ea6c4c6811b11) (ReplayFast.packedGroup 6 0x33ec64d8eef1a89326e2b78c9a9b0f0c8435986ab08c619541938d789db7046c0848edaa1633d5485890f096d72dac6c34d8189fe36026a2c6a7185a3b6a7dfc4ff1f7d3b6e76d86a69acb1ab447b88f91aca351424b8e22998b10ec2858610a1e338dc8784d1d9a3a382a7d6c9fb1c3d36de06c8db6a0fb40ec6e3907d1bb92ece7808e66975331b47ee5027a04e1aa27b1cfcf1ec5409e0a7804b1b754456770880f0ff6235460d86a8978b101c5e24d958c4a356a809c7fb101e31ec87f4b6996d2404a798c16f02c205b47984ecb9ea642047a14d0982fe05e47784bc588623e9265acd3517dd32868478ef0a12f3a9c84b4e2b8b9215bc7154e6f8ae23aca69ac6b103fe34d26d2c4750ae230aa79cc2ad190a0aa26f1cde30d553ba6642905098ff072463f4dcd820e3732756ccb31d5931a635782090432304a6d9c1cb021236ca62ccc59175e0a52751c109043601440548ea2a10b18c48424c75919a21fc7e988d50d4e31d46348fc51dd2233479c8fc51b4a3a4a854c19921513c3621d8e209c73265435689ad0d5e233471c8a0f14223d2414685a11d363c347378f9c988b203c4d68d59188941764d690291d2a41726d7c03f1b5d32360e58b749d9f05bc0b38c9e9b8b0aec8284c799c0e31e25e5cf01213d2e9612a8ba49a6b0ab469a4c458ff6311263fc1cf1dad3116466902116da3d4c5bc8c449fb73cec3058d9d1fb62eda5d2c03f17493bfe70e8f551c4a3bfa622cee118893d3635581df02c22c0c5828f4d0de6407263dc7fb18f53f7e7868fdea1bf41d486f8c7e990332044f74eff94ca3bfa758ccd91d6142b653390ad16123fd269fca6721593bfe8568ff59eea3fd2831c9ab0d5e418c62250af9eaa42bc7a48eff1c6934d635882751a6939be6368e6e96df2dbc69f8bcb02123712775c39b1a4934fe19086b3064e1aac3328d3e97970c843598bcb1dd607347674eeb86421acc32a83271af13ae66168d3c98630c941938f92990332046184f0398c638045808e6a9d8715c42b78fcf1d85340673181ff081619548444bcb97960c84359855f0cc619647f24bcb86421acc08c811b0d4e0c9c5e58d010d5a045408b8c349797102c32a8623222e1794850846908ce2f2c5f88b7b08ee3c0a78ccd7b18193406353832120821aca717c8a711523d4474d815b1c5d3e4625f85c71f2141360488cb89a97352c7e94c519516314287bc50f21ed420e0d290829e672f747994ca58ad232926bec1190236184268dc4b9097e1afa863d0c71a3541267b38e6c9c5f0a1c14586bc98c332145924ff59ada3fd274ec4ed1d39352e6a58bdc983731bc6a58c1a9d1f17247478cf29c1b29947064e2b89d23a7a7facc0d150631446bd4e019c0228647fa4c63942e318a7bacf751c5542b67ba8a789e433c847154e0d9e4229e2705ca091439387e5038e1e98cf319c7054c7998f238326fbcc671c1935b65558d6c9af72aac6bd50aba15637da71dccf90ca638ea6edcddb17e138863928e20a09f2bcc8274b4396861aca5e4cbc90d65434e86986b298cb31943594ccb99961aa2851c4b121452fd65fa90ac9fab3f5435450958436425263acc7518c137361618dcc9ebf2bcc7af4c4d989a38ba63acfd318e9374e7728dd29ab718dc6ad4c1b983641227d1c61b0c6240f25d2c2e117492dbe1908c4698631ab44ca8c309ff330dc1f04fb182a63272828c21b20a1446635682ad223130c64cf8c30a107420c6414e939d26375c7d84e139c263fe45b7513d820e44f2717c9ab0d5e417c7174df79bee3dc47d1860f1afa4132776ceed0c62185a699ce811d5933b646a8d5711d641d47e84c81934226d46405063a0c633b2636c8f918da23da5b6cb07160a2e725b5cb6b16da34ca7a9cafd15fe2e72717cd5720c63022623c6b308ca311a7d8cfb11d35302e318861b181542f629c853d0c2d313e7808c231b75405e80b89ee995322746544b85894212743084c478d0a445a624cf0102a631225dac4ed0c6e17f45da8c4696ef2ddc5c28c4e9c4310e4846512789fe449a7ded04316dd3fc631086109ba308846e85085886a4212626d05f1d99324e5078291142130264cf8c08a02718dc8095039a072324a5a4cb4919753a0e1148e829a9f043c08690f698133e64604513d829644f27a0c6371e81428e20590a2989f313c6a78c4c9ba33cec10d8dd10c1d40560e2890c9e4b13f47924e8d8d5623842318e8c9a9b1aac4718d271a993b366ab8ecd202937ae6938fc49d8f233479c4ba583fe08f2648cc910d552dce21c86109b5f053c0258dae9cff267c73f4e479c8e1ac274ec5c91d392cde4d08d54a217442c3564b3b96762cda7eac2ef165d3e4633f86351f2142561778053057642526e9cbef190a374a792c4d71e494076355901d1fa934ce6998b730d5a35ac3574b9d973a2e9476350b38d6615bc771512da0ce3fe480850bf833a42fa604cd57202a3fe67fc89b497631ac42b38bb0985f30bc6044af98d5e2bec57c8e812259404e5c88f929d073cec10d8e829fb70d9c7ed4fd39fa6404c44a8dfe9d833b043544c3b815a0ecc1f78d2499cf19bc18885fca25f0c341878ed698cb15cc8775041864a31f61938c7d086e0c8437190410c4a0c9c44a8c65225e23346148e0d18fa10d41908aab0dc624342188437182e1aa467389ad0d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x39cc7b08c1d1c5235b46068d7b18a2328c7aa8a03206a2cdc81b8997135a18847df506394c22c247f1cfe31e423c62640c9ab19013c666b68c511e3142be4d590af0d5d387e7aa8b37202e280a64bc9e720692fb608d90a10d4d32fe4fd9010a1bf40e486f4c7f98fe32fa63ac87f132e26b444a86a918ea3a5481a90f11406340c7aa8d51141e3d247174daf9e92439c6418dae97cf2f9c5f68c969a9738146a586a899531aa47cb8ca898a32a0c6284f9993423e626b6ca8b1ad9419e8338e1ea023404470f4d0d9a1a387a70ed0671c39410e82189f09aa7354c8314fdb8c1a3f6a6e9c1fd1ba5404e80986a89b6736cc3534da59b4a1aca87fd0ff0d51413e57a904e98cb09cc63250559c9a1ab289ed13d0d5143f619390fca12b340c8784e5d8d66193c32d8c2699ef44645f950579cd6415a57cc6ab0d5e0aec0788d6115f2368467b82cb1cb933de3558cf70d5e358484a8af919fe4152700c9fb1c01436e353835f21b5360e5d08d82992f325c2d585a89e9b2bf47a64ec7919a1aa43fd8e05112a352c46a880f18f63b1a754c6ab03be1aa47898ea905de014c078811518d232445f74e4d84463932590c6a709622c82792cf250d513ae63118eb8996b2e947354ded8d623a9c6f68cb4a12f1aa43588d351bda1aa40ee90969837306c3544b21886e2c825d8c4130cda181c31b8eaaa01b1a9c3548e91112a22044868eef201940ae8158bb10df20c9c0b791169a8b326c6a24ec389de32ea6fdc7fb101e3b846fd50dd912a1aa477090129d8f3b1c7488c74a0572ec40e08bb102da1acc0b086ab0cce05bc815856b1d013566359856b0cce0c9c6154e818d661a0c615502b864e1ab481586af064a3602815cbb102da1acc0b086ab0cce05bc61585710ade40ac3588fa10d5a188451186a902d605a474083251ab2078c15d8053037e0c6c18f8fc9055643746168ec32066431a86ec6a903c61fec70288cd18f226544868c771c0e22546a58e8b20963bec5d8816f02c21aac0b686b32056279c68690dd0d62238446a88eb0d4e22047488dff1c663b1c6048fad20ba3604356505da0ba27bc80386a900a623348948cd71f4e05344fd910917463c9a803ca71161227ec7934d59864a2ec40b781610d5605b4359866718561ab46ac8bc51d8535663fd8e05119a31e44ca890d18ee381c35488951a963a2c8258efb176205bc0b086ab02da1acc81589e71a1a238446a88eb1dc231ec40790ff205230247d6899f064a288c35686a711023a446ac900713de34747b08c1d188a36043564c45988a43c40b686b302c21aac0b790dd2056279c3588a23112a23844868e3921592ec65d88321188e361a5d8c3210d66361c19286850d5a18846628bb10a0e2dcc88f8b1497631ab45d886af064a34dc6c34bb186421acc6c38bb108d61aa435683250d0a188466290b31bde199c7718b431ade35e479b8c151cea2dcc7b89127214e396c15d805303c6430465b8ec1184636a42eb8d1701e2317a72dc46b0d0a199c85b86a91cb612ec35381cb02122f7c8748c5f1bc6308c8138fef1efd32de3538407196d43a685590e897bf12ec1d98c0517be342c7c78bca97630c843598d87064a1a145d88d7919f235bc35586a90d5a18846628e970576390c08490bf193e326c71085711e6e429c6c64e978d521aac0ee8d87132a1fec70288cd18f2381c44a8d4b1d16384446a8e971df60c8435983250d0a2ec46bc865313ce343467c8d6f11c623ac6938a230d5a18846628a8b101e31ec77090ff20b2267c6048e411d22338c85f8b9d1aaa410c4f78d1d1ec2360463e8b09193e423471089ad110215cc64a90a7227e44048108e371fea3bfc5388a611d523dac7dd8f3c9c87014c31086850d4e32dc6198e83226a30940dc8d2b1f020c7c18d8bf49aab265435689b51aaa26b46fc8e431101390635986850c4233143538cb7080e42325d8c3211b0e0c9435986850d5a18846628ce5093a2c3a77bc6510c523bda6dbc0e51b6d3fd68788ff497b72f6c0928fe09adf1ab435986b10b6a157c6b784df0ca62ec43108e411eb611cc2c28fcf1b263d12687c6b30cc6194c2af8d0e9feb34747d68f61183a2c247fa4fdf8be2161a6c3c32506421acc6c386ad18fa1a9a793c9ad0d5e26543568a031a3a3d8460e8ff51eaa43c45078a111e9231742ce85a11c5e3c9c7ef4f259de63c4a6b7c6b10ca635ba585c50b161538262af8e089b0f1ab419086b319d20c946c386a90396042477881e306423bbc61b8f249b0f0c946c34b6d96da3d4c7a18ecb060e3dfe7c0903b01b23dfa6c3cd871dde1aa26c3cd87014a32343544d8791c21aac35683210d66361c3108a8b1446072c48689950ff638144668c7918ee381c40791151dc2357c3548895209604247488c7b20263bec7788ec71ab630dc4cf8f99225a384c6c586b113ce3eb44f78d1d1ec230741938c7d1c46220462290f1215a38e64fd8e351c71362e35686b3193616d42af86531b1639ec758846d1ec5356e4ca88cd222a31ec763899f11c223ac3558ee1101e1ab431087fb20ba401c7df8d5b09fe3f746a8867b0cee23e44408d6517ca10fc6054f258d661aac35686af1e4a337c1b78621064e3acc5d58d3c9feb328c1938ff49c4742f466f4bab8d5615bc5d58ccc98933dc46244d878d521ab46c383210d66) (ReplayFast.packedGroup 6 0x34c435789ad096e3da471b8d6b208a0f845bb8e010742346480a8d73183204240e582a321ae41f471e8eac9e071a9c3558eef0d51410e4fd87fb101e3b8460d8e6920b2265c4d68e951fba340c8218a031e05325e4fd8c529acf39cc68e8d67192d314e8218d1d1406314a781c9fb1dc2203c3fd8f0313f61714770880f0ff6359c5b88c631f0637f2781c9e71c6a38048768f029bf73a9c35486ab20560ab46fd862306421acc61881e91d1e086c02982bb1e6a3f4c67e9135213e34ac12a8685057605840dc81c31f923e1c70a8c649fa731a4753902b055a37ec19086b318623a3c10d8f35135a0aec6b589fb0d562e8451186a91a4e1fec70288cd1c0e32244718c79121a3bbc0b080a51f92412c621887f064e410418d831f04e22d1c7e98cdd132e22547928e6913ce3f445ac8a711f8a355c6868e95206a34745018f61183a328c8788f551a06283c7a48e2f1a993cd615d86630c4618dc7e4832719a232f479a8b690a2214dc2188b9319e53a3e19086b31bf6188c357863719a232f4288850d08623a3a618c3210d6631a46fd86231d4e40ac1568a230d521aac69387fb1c0a23347038c8911c631e44078ee1183639a483a8e0f18621abc4d68b471ad6086c193904119ba265c86e89e71fa241646ab8e95197e40d468e8f61183a326c2558cfd03ba402c89a8161162607fc18589fb140606e484b8faf198e29c4889909319463f6c6bb4b138d5631a46fd83271936058435483210d6607743118cfd1d4e349c3fd8e05119a381c64488e3101e3b8460d8e6920ea30c44d69041132e3f4481586af1ad633744f38d5721ba416474a90351a3a31e47078b47197e288c7b08c1d20c63c8453880f10372070c5898c2120ae2ccc0cd8f8099373a9c63486ab1a4e1fec70288cd1c0e3224471880f1dc2306c7349075186226b46fd83210d6641044cb8fd120561abc6b5832719ba279c6ab90dd20b23a5481a8d1d18f2383c5a38cbf14463d8460e86a9121a3bbc18d831f13f631d477bcf211946425c5384c3186421acc6fd86230c6e44146188cbd0a1a10c47475093990644647248bf3212604847f34dfb8d521aac3538eef1bf6188419086b30d0a331477b8ea720560ecc3318c9b1b1236946728b53182a3fc46bc8f35216e18c4290851b0a3e193c75783cd22460f4425385bf183230ba6fdc6ab02c237ec79b86af05761aa4029902b043631a435586a71dde0c8435986851ac207a47538f3920563cdc3578d6b18d21aac69387fb1c0a23347038c8911c622047e98e6920ea265c4d68fd10d521a9c77783211a1e279c6ab8c791c1e3bec4fd90671d4e37ec5d081e915f229c43598685055a288c80a8fc51d2a40d468e8a031ec2307482290631eaa07fc7fd8e6b016a32aa79ccdc51e7231940758cf9187e42fc823913d043633ec80e4f378d5231a435586a71dde0c843598685205637ec6b08ea7174207a415686371a1e198c6d28f411e7614442868b911e6e33945fd90051f3e35e485b8bef1e0a174c86b81f918aa30f46d18b2502f239247f582c5059239426d1c6ab19fe03c485f8bf31b460b1c6db4f418d661a143318da50c6e3d0481e8b631d8a333486985db1e2d411e35480532056086c3558eef0d0a07a475382ad029e3f9c12a90471b3e3fb40fc8ccb1b05339e355816719cd37ee63486ab1a4e1fec70288cd1c0e322447188811fa639a483a8c791c1e265c77d86a90d4e3a44511902b101e37ec77090591cfe39344f38c09064237e435789ad1ad63a5465f90351a3a3d8460e904521e2340c44a913ea08b40ac10d86a90d563bbc35986851d4e0ab479081ff05c23fec8228db89bf31aa463486ab0d4e3bbc19086b30d0a233447187fb11023f4c7348d271bf641644cb8e051c0e322483a8e4d13ce302473f8ee1101e31e47078efb1d22288c753902b112a37e459b9017197e34747b08c1d13f6280c82a8f55141e28442d090af19c645040848e6b1e1a42aa82ac6a90d563bbc35986851d4e40ac1568f21194607fc18590551a6a0b8406f8a71222237a46e68e5f1ba631845f94e4d8d561aa43538eef0642343a5a9c62116a618526d3c2550d5607a4641901d1b4e308c33785f69d4f1ac4190832719b94446619902b007e072c7254c7b912a31ea71fc7fb112a352a673ccdb1b6e18246734f119e2211d423986851c7e44426dccc6919fe40ac1568ca31e4229c46dc8ea71c9a2f326dcc0df1b7243445ed4db983fe0b846dc8e4498d331a41908c469b2b37143574cfb9906446288bce731fc531a663483210d66118c1939116970f0fa41b68f0698d30c843598c69170e1aac3548cfb1b2a077476d8c9b1a8a30b485181531842308c6568bf11a5a31245854d95a0561abc5b0863709da13fc6ca8c87086230b42918ccd19c12e1e35586a91dde1a9a841c6ab190603948418da298d30c84359866318d240ac15686ab0d52077432a8b870962340431183270dc63f9488b8c650ade15c47d48c2d1cda2da41ad8b211ba2439476f86af223604246cf823f1f612e1e35586a91dde1a9a5b4cb691d713f8e7128f611fc52ed65da8b869e4329845848f211c1a3c627cecf9d1a7d38b67aa8c1d1947328c7168d6d181a35ec5848c50a02f2cdc80b4c9189de363a634cc6906421aca634c6b10abe19643318fe49c532c247cc8d571a1a)) (q (ReplayFast.packedGroup 6 0x31a46fd90f706421acc6c48ecd16be329451186b120560ab44fd8bc516c235ac4f387fb1c0a2334703880f1dc2306c745890d209631e46218e9d199a0c7c8828ec7135a2d1c6268d0d064e31f418d899720913a766348dfb21ee0c843598d891d9a2d7c6528a230d6240ac15689fb178a2d846b589e70ff638144668e07101e3b8460d8e8b121a412c63c8c431d3a26b45a38327063e31f418d8ec7132e313474a8d0d1969412674a8cb5a06a359c5018f61183a328c8318f55196a31d2652cbc50d0632948244b5f864237ec3598b5f16ce15c41938eb296c31acc6fd839f0d5e2d842e48cf29d9b0c846fd86b30cda194c2af8fe4a1ef0c846c483210d661a9c6fd839f039643dc7c883b50b8a403c341856b02de3de47138e5d1dda16a287bc7fb1c0a31a44668e07101e3b8460d8e8b121a412c63c8c431a523dcc35390f706420c9c8068ecc9b131acc6fd839f09760ecc6c48f0920d61a14235911d0ae215bc3278f0d22463e32776c6a90b5604247788c3707c20fac7768eae9d9b3e64511902b055a33744f38ecd19ba279c6fd902b1762350488089fb1c513b3635789ad1ad63b3481b89fb1ace40447148f611cd630745d290629f4b17747d250f78d620c841938cdc9bf740ac6fd90f706421acc85d86af171e37ec87b83210d6642ec357900f02de198c2b586ab0d523c0c0f4902b1956336c1d08d4b14e242647898da1200217347ef4d4b9bf643dc19086b3217626b463486ab1a4e1fec70288cd1c0e322447188951a9639a483a8e7f121a3f1482f902b0d5e35ac3418cdd13ce355c85f89971d2a40d468e8c791c1e2d1c65f86a913f62e8443f8dff21da35346818c53183a38d450180e515fe15ac8778cf9201e05bc3118f0303d2418c6518faf0bc6318c7b790e706be2e2c6cc8c1708b630825c7c21b217e3c0c3548dfb21ee0c8435990bb201e05bc5c786af20560bbc7a68c831f563aa25c7ca7113f637ec87b83210d6642ec4d68c690d56349c3fd8e05119a381c64488e3112a352c73490751cfe24347e2905f20561abc6b5868319ba279c6ab8c791c1e2d1c68689971d2a359c81a8a03171e3dc478186a91bf643dc19086b321761abc02986830ad643bc807816f20560aec8488d2b213e09546418e6b1e9a41846d38c1d1d4d2e3e6fd8321201e43dc31186b30d063f2c5c783b90d5642ec3578f0320023c4c7c986a900a6198c0f4902b0576168c1538f4b1a222e241f783e7017639640398c910bf93eae1668faaa17f43dc19090410d653a9e2ec906297431aac6fd90f70d522e8463486ab1bf643dc31186a91e0607a4753902b02ce0c0485f90b90d5e3b3c34591071eee10d466a8f3b21ca30fc0729092974339fc7774ecf8d563bbc35450b9864642e287bd0f70d5e3a9c6348ecf0d660c0435581670d4e1aa478181e920560c6415d821b1742039406c8cdb187e42a4673912f1d852e8681590f70d5e086c78182bb0d521a9c6b08ea70d5631a45d082ad00a637ec6a7868b1d9e1acc0b38301217e07a46418d2b1d6e367c88c81f91c92332c5f750f79bf6353c3458c690d4e1aac76786b302ce3a9c18090bf0d523c0c0f4902b0c6e143c87b8dad1b0213b41398ed520e63fb472b8ce7055a2fcc1528f049a9f1a9c3558eef0d513b3e35386ab0d523c0c0f48dfb1d4e31a481586830ad6198c7678d4f0d5e014c675908321de447c7dc8cf91ece432c85f82bb1b1e03948998c3f021e183a6c7c6af1906086c6c78d2b09de3dc42fe85d32079420e3538c690d5637ec341856b1d9e3a9c18090bf06320c7417d902b1a9e1abc10d8f0305761aa402986ab1bf61a0c2b58ecf03d23a9c66d90831a563dc475b904719ed33ae35486a71dde1aaa6a7c6ab1bf61a0c2b58ecf0cc61aa478181e91d4e40ac31b850f0b8236b46c08d4f09da33ac1568f9f1cae3bbc7888f41191609cc6a48cff176a086c7824f039e0631a446688e30ff6203c7708c1b1cd21aac6938dfb06421acc3418c7b21fe41647028e07191241d48158ce919ba265c4f38c09227e42e473f86af135a24346b58e951fba340c64b513f8d561aa43538eef0d521a9c748888118d2233447187fb101e3b8460d8e690d56349c6fd83210d661a0c63d90ff20b233a44cb8e051c0e322483a8cdd13ce3024781902b223e3ee47b388951e8244fc35789ad206e340c6b58c969e0731a43558d270ff638144668e071912238c4078ee1183639a483a8c791c1e37ec19086b30d0631ec87f90591ee640ac78190b90d5e26b46b5905f208633a466e899713ce3a5460490351821410e6fd83211e0639fc35583211bf61acc3418c691e0642e43578cdd1dee198c2b58ce9205635ac44a88cd0ff6238c4078ee118f643fc3548d27121a3bbc43f90429cff188c35986831eee447c7dc851320913bde77b902a9e0731a43558d270ff638144668e071912238c4078ee1183639a483a8c791c1e37ec19086b30d0631ec87f90591ee61aa435388811d223c0c6748cdd132e279c44a8e7f181244fc59b9017182332fc68e8c1c9e071aa43538e91110231a446688e30ff6203c7708c1b1cd21aac6938dfb06421acc3418c7b21fe41641da8ea720563c0c6078c11201e1714674856b19ba447c7dc816f132e43bc72e82ad13ce378444a8f6719f216ac89f8fa31e821afc68190171d5e) (q (ReplayFast.packedGroup 6 0x3c82598cb9718b52eae7438b6f00de07345998b3519f21aa45dd866717ee026c7af811721fa1ab45de81c719b20c9c61b81dd1a5e2eac6134b3396de07340378667165a2ccc59881bf03763082596c16f21f92cc65988b2d0301366e5968de7166242dc0c04de796de405a743ce87064a40aa743cb6f1d0e01bc0e681c11669382e7df8617135a17cc5388e0a96672ccc6f350c59f3e188431190c51b35416e35689971ad6416c70b500b985232a4745904b121a402c35388811d22437a881c161220541e65838b0320f241ba6c2ca11222d36ce01d814f1b65391e5b786b11c8e3a240fd8e7c9bcf2ce40c0500382d2400a86fcd1f21bd30ee25d8c3a9c971a9c0ea8f9f218a392a7cac6a70d7a3e5416f8de69b371ab43538d9b190603646c28cf10315408e03781d90612061a80bc3252055445e84d9116a06f40dc80b902320692dbe5b786a89f7b3a547de4b6b9ce62dac6b34fbd9f7a32fc6b38fe29d2721fc77e86a71ce6359c5078a111e923a542d08e931e6540b67e2902d1d912fb60848beca05740ac694821b0d5e37ec3548f3b06421acc7a08b611d322f1420a846d0d4e3bbc08481cb18d632ba694cdfb205634a419086b30cca3b84341900f0ad63de4237846d1db2397432886a9224a188c85d8f930d5e18c431a8fcb076a0e7c75785c517ce346c1f04ee18d523b848158db5055a288c19086b31a5243b46fd8c690ff638144668e0718f202940f191250c46334479a89fb1ad60aec0298dc5135a3cfc1938c7d221a09c413a8c651e12406c71f8cdd112a35f44cb8ef319f224340c28b591d16279c7088fd5209609e47648e1714e2283c7054ee19b6a288c19086b318d234a47be90ed1bf62c243fd8e05119a381c815880f1dc2306c7458d89073e24346ba904b0d5244945e290611ad627ec67989ad168e38b44f3832718fa225476389971aa2313474a9017204234346b390f118a630747ba8ca31e423bdc6b68a7111c230346f68d7b1d46314443f8f9c9c5b0c841938cdca0c30c845b04e0b989a3a5468690351406382c8308e2c9b6b0c84358832719b944368868b33165a046c8728db49afb2ce45988db51842046c8724fcb9f963d9c6be8f71165d3546770880f1efa43b446687fb1fba354477a90129a5337ec8158d29188640a431186a903c60c84359866521761a0c5e28cc10d5e3b6474080531ef211bc7c982bb1afa39b47b88dc91f4e31042778c231e5e17542fb5029988637ec8148321218540a63538c431a52072c35481e302120c84807816f1de13b2681c8deb9bd63b22621cc4306421aca764cec92051310e8158c431bf619942af86531fc9310e35882ad13ce31a462186231bf619945118d290ff638144668e07014a0c844fd8cd11ad60aec6e28f351e7e0c9c63e827104ea31947d089ad1dc63db471f86a9132e3bcc237890d191a3a2c6ba81e31972412c70b8f6f1fa2355c8338cbd185a13ac7d38a71225644047398f61183a418c2ec85e117b241c265ecd290d52014c0f182bb205632f48728dc91f0e42446958c9d18460b3c64190db1c0617da7d3c6a900a63e9c167912899a30c846fd8bc50c461abc31b832719a22da4288846f2119310e6948c430d621a9c6fd902b014a072c19083270d5243dc13b8d951bf634a435380a503960c9c87b856f0ae21ac413b8665205618dc6c08d6108d641ac78691431f4a32f26b0c6a70212078c6b081cb014a1ac41568b7502de39f487e81f921ae3dec5928d9f1a122c6c81850f79dc63db45ba4c439bf619942af86531fc934a66fd8d2906421acc621900f08de3292621c7fb1c0a31a44668e07101e3b8460d8e8b06423624486904b18f2310c6fd8d290d662f14311839f0cda43dc538902b14463e4435889e716c227ec6b586a919e626b45a38ed30b9a0ae47c48d391d8e417c6269067064e31f418d89971d2a359c81a8f611406307474f8571199a39b45fb8b8716fe37b47838f2107de3d546d78c749d3f1acc1938e9f179217c421b8cbc9da71fec7028c69119a381c4078ee118363a2c1908d89121a412c63c8c431bf60e7c69486b3178a3e446798b47135a1aa48158b611ad627ec35882ad13ce288c33690f714e23b4c7e48f4900da09dc84d8327063e31f47f28f6d1d8e265c67c8c4d1d2a39cc81a8f61140630747aa8f2103fe37b48878dcb00a231fc7a74cf38b9244146794f9186420c9c66e4d299bf60e7c33686a706421acc6c481cb1a523e441da85c5201e15ac341816f1ef23b6472e8eed0b5134a6634880f0ff63b8444083211b1224346948e05119a381c60d8e8b209631e46218f730d4e43dc538902b14463b344f38bb10d5e26b46b5905f189a27ec83386a91d223bbc75188e11bda29847128327112a403481b90351ace280c7b08f211eaa42c48808c6d1aa52ec68158ecd13ce288c634880f0ff63b841908d89121a34a470288cd1c0e306c745904b18f2310c7b986a71bf643dc5388bb122023504354900d1f32355c70e8c811d4627ec6f68e7314c23d8471283271b023c844cb8e1e99031fec7028c69119a381c4078ee118363a2c1908d89121a412c6948dfb201a3e648158bb11a8231e46218f7322023b344f38d571c3a18dc51186b30cda2d84640841508da34747558f61183a27ec5018f55064e35e42ec8f209d9b0c841938cdca1ef) (ReplayFast.packedGroup 6 0x157c35882af013e01bc0e68e9b0ae6392c69e811b0ade15c439c8eb9182a1a9c7278eef0d5642f410d8fe920620104711814d02a202b487681f916ad42f669e811b217a1ac4157806f039a1ab427f90690a7614cc6c88e631bba43845968bad19413a6e1938e9b064a40aa74dce4b0ae6157c35886af0e72027c19282af00de073474d8de7163205bc0b4816b037e42dc87081811b8e2d2c5958bf31a66435c3568c7d1f2d2c662b9855f0d621abc2b785710e7215ac58c809f064a3ad4470831b063e0abc03781cd1d360c8451189ad1bce23344f38e911f6a060c5aa8a61216e11ac66c890d20ee381c5f68de7119a027c83b8e07121a3afc53082af00de07341908a23135a1abc7488f3b0a16414c5c18b7f21921ab44cb905b0b9a423c62d8f0713f6203c6b58ef1112a11e487a810917ba23e401e887f1d1639a47358d1f20963f1484d8e33189a3a547128fdd1ce640d46818f6121e23c825f6ce6d17da1844353888118e636cc778904d17022df444a8e8b1cd235d47358c3703b6203c8258c5b1e86347c5a390511bd627ec84d8995189a3a546a64f979b661a9a6a6ce251ce640d47b08a031eaa3c8275ac2af00de07341908de702c207740c18cf9216e392c7988ebf08d611ec7788eb520a62e0c5bf8c5a96331ce42b8856f1bce157c35886ab02c22c640e6806f064a060c85b8d4d0abe1ac46f38b19039a1aac0b0856b064a392c39c806f030642dc67c82af013e3a6c190856f0d5e15cc6e290510b9a3e5c48690f9093e339424c849b0c222dec5bf8b9b07be43d401e80411fb2344c5db8c0517193e5e6f388cd0d5e15cc2b58b19013e157c3588dc5101e3e5c7038c890d5605840e68bd120a20adc2e689fb04363ed41928e4b0e7201bc0c190b706123a6c7688b9d14c2349c4718c67144626b44f3904b1c1e2d1c63780f10d5e1aac6f381611f0206646fa82e7063e2fd40ee8321119a44c418f9041183e1a9a898ce93021244c488c8fe098df203c693856b0642288c6f388cd14e22c246378b0914e215ac1908a230ae215bc2398b85093e33948a3849b16fe265c1ed8fd10b06355c6c24c6f9dde1a9c43f8c7d18de265c7348fd11f8a3ef26a6c6ad1a9a3bbc23991469a9b31f43534e9394c23e5c7038c890d56349c4718c672096383c5a389ad132e3f446ab8d0d1c4a1abc748887f18de22547348d1f1d263f146a68f61206e425258cc32520553a6e6f3855f0d623a6c2af86b10d5e2c64192902a9d371aac0b0819b1f020734192902a96330c945d54e4b8c46392a58bcb17163202b2876cc37097643ca798c66719b23572748c3271d221aa2737cf9b169644e261ac16d0d6605bc0b08c3518552d563588307030e2d546e34c358cce1aaa801c1cd0d62400c61a4e91864a40ac04f81cd1d221a9c73786ab22063cc435786231a793cc67988e6f0d56379c74886a7064a40ac19086b321da3a6c0e6809f22062c0431190a71a7a3d447b28cf92012194c5cf86b1055e438c18f831b053a38bc5fa8dcb168a32ea7a8c3210d66157c7a850ed839a43b45808b051ae23b448a28b1d184a33e43118bd69cdf3cc473783210d66382419283210d660e7c35786672056073474886a71ea239746138dd70ca22c326ebc6b1055e379c03786b31d221a9c6eb88a9114e3cb478e8e1917aa162c2c3817d228a2ebc2778dc71b960a741508b489ea30c9481586b1055e01bc19086b3013e3a4435388a9114e056c7a882770ae215bc736831f06363b7c15b8df5060e3c3c7178dc69cdf0c8435983251d221a9c71586231a7a3ae421b8e6e961b22a458688a69e630c8435981610d56199c0b78325205622a4453815b1ea23cc46bc8fa10d6233e403782af21c2371c5a58e9b1e1e0a246fa4b338ad61aca73cc16f02c235643554cf58ad63d92586c5bf0b962c32600cc0119ea39e2826c1cd2099400e0379002a1eb073487a4df38d66199c6f9513ba2761aca743c6b321d63d9289dc66722752eae04f8bab1d0e2dbc03781cd16662cd41858a6119f2233444a8c290d522eec7be890d21da300c33390fd20ee11bc2368bdd064e3a2c6ba8c27209615cc74681150212046c353887f2142188c6608f3b17222e5c7e78bcf144643246b189ad168e1ab44cb8cd9101e27ec7e88d6b0abe2dfc68f89e718b63b24626847b1d2a32fc5b588e1206a38947b08e331fba4252746cb6f166607340378bbb0cce2cd467c8327184e15ac743890d16de233444a8c2921da2ccc354907717ba3a2c8258d751efa199c0e6806f17762cd487e81c703ba3a347e28f73060e0c240ed81e51e8632e461b8bbd19f20c9c613846d08de288c77480e301a2062c0d78b391ee215cc193912520a20adc1cf856f1bea332473682e7189e2cc27b8c6ad132a3f3c30b86111ee236ec78089fb073e33342af8cc91702279c1ed85811422382a774cb331d0e2dbc0e681c7186e01bc5dd8667166a33e43548327184e43f4236846f17563ba45118e87121a2dbc4668895185243b459986a920ee2f74745904b1aea3df433381cd00de2eec59a90fd038e07747468fc51ee60c1c18481db03ca3d0c61b8bbd19f20c9c613846d08de3f3c30889fb073e33342af8b81086e2df44f386a7224a423c06c89950b02062c50881af1c163322774c6ad224a3ba4666856f1cda2dfc5985095a12a)))) (q (q (ReplayFast.packedGroup 6 0x43ac6424e4b993e0c9c86c86211c963314672849d1a5d392e3588e4b1f9a329c3544fcd8222044c6424c9f9c620c9c64f4e4b813e40aa86cc6a9064243647188e4b064e30d2725c6b121b2392c1908e3120561ab402083271f9a36f47438c849f9b392c19083270d6243647e686af1c621ab47598f410a2214346728c9e9e833f3419086af0d621ab472590d91c623d04759d02b064e075403782b300823bc477790f5186e1aac80f8e2b07623aca86cd0d91f2a40ac83481d50d621ab4159806f1d322d5472583211f9a1abc583804118663d5c354831b063e421c5a68f3b1e813e5677786a8a10f421c7428f949d33058486cd02b0d5a1ac403782b300823d5c86c83210d5640ac5838e4b02de1ab4358806f056601040b581691d322d347948e2316222fcc1938b291e363572794cf2903f2370c6cf50d986421aac711906920561ab486c8b071c960754358806f056601041938b551c762bcc57a8af722323b94732904f169a2c448438e8517e62c9c5918b291f02386467c9077184a3f1c83290891f3e37d45a88db09c771aac81581d50d6201bc35682b3008238ec68786ab1c76392c815906906420c9c35586ad1f9a1abc0ea86b100de0acc02080991a860e8458f8f8520d21ac481580991a860e843568041056607545fc806f16aa392c19083270d563f343578b07186e2cf405890f506360c7c69283b11c561aac81580411e623ae473790871f2a1aa27c2c1c7227633e47378f851875343e04c80aca23340ac0ea8041013a02b271dd02b20d2075435886ad056601bc5aa8e4b06420c9c7118fcd0d5e2c1c0208e3b2276389c6ae8c8f2232027c0e38b3d16b60c6c8188d0f16ba421c0fe8b56a23340ac0208f569a1f3ae47ca86a89f9b40ac35886ad008201bc15981d51f9a02b404f902a9f9b1ac481586ad008241a458383211f9a343c15991192216370474d8e4b1cee421c7428bd1015640aa5e8cbd11b9e3e3c79f4bd18d562f4415c90d50552034c1388bef1c9e1aa25e8c6ad05660104885906903aa2f448178fe7187233fc8118ed69b873ff46e150d5a056075486a8fe09f9b1ac481586ad0566010488c910b1b823a6c5838e4b20d207540378ef11eae027c18f8b3d06363f34358806f0d5a0acc0fc82711e162d5a7e6cfcd18720b7c78a90871be93c5603783071e2a2e7c5f78ba721013f3676b83071f99446610d86ac9b8340ac74d8b070d5a0104358906900de0acc0ea8097015a086c13a8dc122162d5458f8bf301964462817c2df205d3a6e0b586ad1d36034c0bd8cb30d6240ac35682b30082442c58383211c9607540378e551c623f046e38e7d19a62e9c62b80ac9d373954190902b1d361aa272ac32718694386356902b0d6201bc15981f904e23f048708fe91ca92c1e19086b117d603645838b031c9640ac0ea86ad1b561abc1908c332056338c35680410d6201bc15981d5012602b40608e4b01b21aa40f1814b1b7a43cc09a831f03f209c416f8b569b5736ac72486a899c71ac43568e4b06421abc67186ab01b240ac0ea8041201e1aa40a58dab220a40ac358806f056643d47158cd91dd6027c71186b100de43b413890fd1f813bae7758b65064e3ae2775cd391dd634ea807c6af0d520c8457b8af517ee41a406c8e4b20560754358806f0d5a0acc020814b026a0b7c66980ad201e388c193816f20561ac403782b31b363e8485b8dc7167606045a79079035a37d2807c3271f6638ac79850d58d520bc45ad90d49a1f0eec6874e4b82121aa25f5cce317561aaa88cc06f0d5a01041598f571fce032416f8df4969b1ab435881fd169a4462687cd0f17d61abc3458b331c96403c877816f1b2e447c7dc8f67201e05bc86186ab1c962ccc34590ef17d61abc57e8be7055a402457f8afd17d61abc86186ab17ce320c5ff8b330d16447c7dc8f6717d2397464c8c0f1d0639fc72990850d520bac31a86bf0096077468285c520f60aec7b48c011cb232c478f85f6a013086c3538325205640240ea90c521f5365e6cb832520fa0abc815507d99f2430c3558cdd16660c9481590091d0e1aa483e8e4f1909365e599868b223e3ee47b38be921861aac72e90ef181e2fac35786a7086a12ac3118e7f1ca6421435482eb0c6a077435f8d97178611645e38119193a33bc5d94d0f9a1e1ac26cbcd971bbe177c6ed50fb8c2243ec81e4be799d21ab25f5c50f064a3d025f4cbe917d62f9a73cc6f91cf139be8048e6f0d65400e5b790029eaf07347ab507784ee41da6e7cdcf1be52eae8158bab0d652e7e5b78b9e9b8305ac6e04f2b96de3caa671cb6f19c5419661c90651b3941de73185791ef530a65b788cd1c0e30a483b88929f8722546f38fc2a02f22546f388cd18512dbe5b79016a0d32dbc80b4e9b9d361aca805d00b0d653cc679886b29c47199c3594e2b9c561aca820d0410d6530ce61986b29c7738ec3594e619cc21aca89cd1390d65303e60786b2a1fb43f435950eba1d61aca674cce90d65427684e86b2a01340243594fb39f661aca79fcf3f0d653e6e7cd86b29ef33de43594f1b9e361aca666cccd0d65336666c86b2a06315bc3594fe98e721aca60ac46d0d65323e23786b2a0cb398c832506d966a41b2791cf23191d392e5b7901699cb33943594cf599ea1aca850c1190236042485086a69d3715ac192831f064e) (ReplayFast.packedGroup 5 0x44848728fd11aae343471290590d520aec0298d7f1ac541664078d1f1c66416474a90351ace280c7b08f211eaa283c5088f492202317420490cc9cf340ac0e686a9064243643538e791cfe0c8486c86a71ab2323c65286b29cff1aac0ee8e7f038d333686c86a70c4633341938d3c999b0c9c86c86a7064210dc2188ccd0d52436435383211866188c77886ab086e388c6158e2b19b13bc681581cd02c207741938d3d02363bc286cc321064e1ac486c8c9f17d636043574c9f993e35e481586b100de0abc7cd8cf921b207545b78ce9007639bc8368c351666393c73e89fb038206ec18d831f14463fa45fe816111c22de47238621008239ac5f98b2b1e1e2ca40c081270246301c7a18a6113ce2dbc4668c67132a243463b88811dfa381c8a4904b1df6426c712902b0d5231cc7348fc5181239cc7b08f211eaa280c81a8e95135a26ac85e86b29af343646bc8cc5121a40ac6748041132a2dbc466809f02de30a46fb8c771ef607540e38b5b0d623a245308e9113ce0c6c71390d91af2331477786a89c4f1aac7138c8f182a2ccc8188fcf17e2288c35488951d7a3ffc7368b7503b62eb45be888118e6203c5b6908f1a3e402c7a385811d923bec4fd8a11189a3a5484d8d4c9ef704243544ce999d204243544ce9a05633a404f86b1055e43643108e4f03aa01bc64f86a91ef61aa481586b100de0abc7ab809f21b23efc3108b6f1c9e075464f8b4f16522d5481586b100de33a41578f57112a1aa404f8a231f7e43643108a611c9e075464f8bfd15f642946b185cd1fae360486c4fd78d5e3f5c5f5880f21ea32a487c831b227227ec80b8b6f119a3a2c5948b9d1ffa26b4357831f169e3f0c354902b0d6201bc4f381f903ee2cfc4ca8e8517e638445888e1718260b9c1778d471bea29c47958c9316122384676911696ab39f45aa8ebf19f243ac73791391f662cd481d8bef1e4639245f98e63226e37c45ff8b111baa07748124dd587421aac6ea8e2321da01e45e08c589ef73e6c7bd8d791d7e2d040b78cc517fa2bec6b18b750b9a43d487c4ebf9cfa40ac04f81d51af2331477786ab16ea35e4647902b013e43d46bc902b21da389c75f90311f9e34e45f88fff16fa399a662c621198a12745878ce4a1f340ac04f81d51af243e46bc816f073e44ec79881c707623fe287cc6ab1dde331467250a597fa027c0ea90a5044e2d0435791391af243e40b78bad1dde2dd40e386ab186e43d480f4ce999d243627dfce4f2056327c7234e4f8d524364310902b1c9e3efc3574c9fa056327c72586ab0d5238c45fb8cd91c9e38ac3574e319c62392c3558c9f02de1ac4193902b1c4e)) (q (ReplayFast.packedGroup 4 0x35ac14f8b1721c535ae4f38ccd0d5e1ab46b590d90d52379c4668e2320563d7c80186b11cf204546428321144637144fd81c3101e24347494b178d5e2c5c84550e3a056379c19090e319f233d2711c6a91cf20c848508e23202e070c486501793ce333435786ad1ad6265c4d690170d52379c466889521b221fc77e8e9117ba3a2c8258fd11aae0c843588bab20563d7c8018a611cf2045464290a11e761a9c60b82b320b6188c5118dc513f6203c6868d1f1c4a40e48168e95206a359c5018f611e423d548808e6b08123b9c5df8edc9c47388c7bc85a71eb939e680b86a91bce233444a90d910fe3bf47488bdd1d161ab466686af20563d7c0e68d6b135a416c4cb83210d4e279c35883271cf2288c80189fb14c2349c5d58e6906420c9c81581cd0d524364353816103ba071c8598def1cc139a64708e69213a1ab43548ccd0d5e40ac7af832102de438473e509da13a06f40f1890d101e412c68f8fd1205a38cc6ab8e951a1a40d46b38e2514063d8479090f11eaa340c5d49100a13b436435381c7086a0c8486c86a7213a071a693c6ad20561aa466686af1ebe39e48018a610d6227ec10d8a23064e405c6f388cd112a436443f8efd1d222f7474581cd1ad626b482d899700de0c84353862313ce1aac4718d2702c207748818e6920ea) (q (ReplayFast.packedGroup 1 0x40ac19090d920821a9a815d02b013e0c9c3548e7921423cec86c86a7182e188c87281150d5a3334357902b1ebe073435882b300de321471186ab02c2) (ReplayFast.packedGroup 0 0x32520560c9c1908cdca057))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000004000a000000008000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000004000a000000008000000084000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000004000a000000008000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 123, 157, 159, 174, 215, 226, 229, 231, 235] 0x8a40080000000004000a000000008000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
