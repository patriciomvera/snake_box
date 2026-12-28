import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a66d4d8)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1508f0)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15269d28e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145683504)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x10aa13) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x185703604)) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d239c64869)) (.fork (leaf 0x10f1a5) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846e8d1)) (.fork (leaf 0x110197) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f45682d) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x142854)) (leaf 0x17a2d459895)) (.fork (leaf 0xc21742681d) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f879) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17aeee2a4)) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a6ad292)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1151dd)) (.fork (leaf 0x16a2644a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21d439865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd619431823) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63746d89b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2bf)) (leaf 0x1da374668cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15229c52889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x168eca29a)) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10c159) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 48 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1418d2)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x176ee62a2)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1566a5290)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18c7112ae)) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x109151) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1656c3298)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722844c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 47 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14267d4f8)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x180efa2a8)) (leaf 0x1a232462889)) (.fork (leaf 0xda1942682d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15e6b5568)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1da2c45688d) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1468dc)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434831) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x16c6d129c)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc48831) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 41 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13b66f4dc)) (leaf 0x1762d459833)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x173ee02a0)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1546a128e)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x85))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62b45588b) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x146685508)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1021842e851) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14c868)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 42 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14167b4f4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e841) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17def42a6)) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15ceb2294)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1622b45282d) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14ce92522)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1d638c5586b)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14e86c)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x10114b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14227c4d897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13e675282)) (leaf 0x1e62dc59893)) (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x152874)) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b435865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee39c53867)) (.fork (leaf 0x15629451883) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x149862)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x6604c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1161ed)) (.fork (leaf 0x1d62bc5582b) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2b7)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d86a)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x106a0b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(start h 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x144681286)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1558fa)) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc35867) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14b8e6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2944682d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15069928c)) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432863) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x16f6d729e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e636c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0x122814))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 42 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 54 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13ae6e4da)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x172ede2a0)) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15369f28e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432863) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16224446889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x145e84506)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1568fc)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1626bd296)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0x420740c815))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 55 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 42 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x140e7a284)) (leaf 0x17a2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f841) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1538f6)) (leaf 0x1111c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15b6af292)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a25449815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14c69128a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0x10716f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722a453889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1696cb29a)) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822c4578a9) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 48 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13de74282)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1776e72a2)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1576a7290)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x5b036))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2b3)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x165ec4298)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 47 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(start h 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e4fa)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x181efc2a8)) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a29451825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15eeb656a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14f69752c)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14f8ee)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1d239462865)) (.fork (leaf 0x1be27c4d897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b454831) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 49 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13be704de)) (leaf 0x16a2cc51833)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43d875) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1518f2)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1488e0)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x87))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1448d8)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c821) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1646c1580)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644a889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x141e7c4f6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043c841) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x154878)) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15deb4294)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x109147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x16b6cf29c)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e63ac71863)) (.fork (leaf 0x1be2844f897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1e638c69873)) (.fork (leaf 0x1822c457831) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 49 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 53 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13f677282)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x179eec2a4)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b435865) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1596ab292)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b432845) (leaf 0x73066))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10e1dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2bb)) (leaf 0x1d636c6588b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1686c929a)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 57 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x144e82502)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d857) (leaf 0x1101f7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x184f02602)) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x160eba572)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xb214424809) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14785e)) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1706d929e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235469855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459893) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 60 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 50 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13ae6e280)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea35469855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1726dd2a0)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61b43582b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x152e9e28e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x145e84286)) (leaf 0x1722dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15687c)) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x161ebc576)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846c8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 55 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1428d4)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f861) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x153876)) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15aeae292)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda19422825) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xba56d236))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2b45582d) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14be9051e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63746d85b)) (.fork (leaf 0x10e18d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x63e)) (leaf 0x1ba3346584d)) (.fork (leaf 0x10416f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1622a453889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x168eca592)) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc56831) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(finish h)⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 52 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13d673282)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x176ee65ca)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x156ea6290)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x5a034))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x18ff1862e)) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1656c3584)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 47 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x142e7e284)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1816fb2a8)) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x15eeb6294)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678af)) (.fork (leaf 0x1da2c45682d) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x16ced229c)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17e27c4d897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c457831) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13be70280)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ba35462895)) (.fork (leaf 0x104a07) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x151872)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x148860)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x144858)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842c851) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x15787e)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239454869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14c8e8)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33827) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x141e7c284)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e6f52a6)) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15d6b3564)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0x10c16f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14e8ec)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17e2844f89b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c457891) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13ee76282)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1528f4)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1498e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x6a054))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1181ed)) (.fork (leaf 0x1d62ec558a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c619c32863) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2b9)) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x167ec829a)) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(start h 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x144e82286)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xbe16c2b84f) (leaf 0x3ec3f87c0f71cc3585b076))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x184f022aa)) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1606b9296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0x19222424809))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc33837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd219431845) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2b45588b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x16fed829e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235469895)) (.fork (leaf 0xf61cc3583b) (leaf 0x122894))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 50 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 54 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13b66f280)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1736df2a0)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x153ea028e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xca18c22825) (leaf 0x5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x146685286)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842e859) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1887092ac)) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1626bd578)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c31827) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 42 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14167b284)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17d6f32a6)) (leaf 0x1151c7)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14a8e4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11518d) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1696cb594)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 58 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13de744e6)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1776e75cc)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14e29451883) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x157ea8290)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x5d03a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2b5)) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x165ec4586)) (leaf 0x118a2f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 47 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1438d6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15587a)) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14b866)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x14fe9828c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da374668c5)) (.fork (leaf 0xee1d439833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x16eed629e)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4b88f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b448831) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 54 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141852)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1766e55c8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x155ea4290)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x4e01c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x147e88288)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x10218428821) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18bf102ae)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x164ec2298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 56 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 47 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14267d284)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x20220438861) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1548f8)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15e6b5294)) (leaf 0x1161bd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2c45682d) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14685c)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x110a1f))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722c454889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x16bed029c)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457891) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 49 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13f6774ec)) (leaf 0x1722d459895)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043f87d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a6ed2a4)) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1ac3284d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16629c51883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x159eac556)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432825) (leaf 0x79072))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec5582b) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14585a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2bd)) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1161a7) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1686c9590)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x120890))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 57 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 48 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 52 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0x112a23))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1616bb296)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846f8d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2b44682d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1478de)) (leaf 0x1f22e45a839)) (.fork (leaf 0xda19431845) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3746688d)) (.fork (leaf 0xea1cc31833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x150870)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x243c0c441ab835644d219ec1ab22650c9e1938c9a86631ddc3a982bc865b315463e43299196230c46a82f51929072664a81c91926218442d42fb85f63252193c39519ee0e5a192cb771af62dd2190c7dd0fc232aa18ed0c909ce432a18dd1190b62446a18ac9b11a5e26ba0d5d12d035644ba188c81d10360612185c2a517e10bee615875710a10bc64f982f085f3314c63e42f79032205c0c242f5992e06f411042f38efa2df2178c9f103090bbe086812503110bb63e68d470f9d0bae48e8c9c85d3244c4d342e7896633dc25a4225844a325a110c221192d0b9626b8cfd09b10b8e4f68aa915090b7e4fa818485b306ac2f1422b8456325a160c2cb058a05f203ac0750d52326a15fc4af096e01942718186852b0b5c14a42bd833a202c39787268577046426842b990160ade6048bf2856b067439787810e4d0ace1158ced04490ac61e183bf030d0abe45288a719550ab64d58d5b135d0aae5fc8d7117e90a965728ae703090a8e22a859e852f28e451e8188852b0b3c0be42938ea62b9c39342918fae350c3e8428f992a172c04181de85170dc41b7817c84f70d841ae817c84f3323c212827780e2033a139cc8f084a01d4067420393ae080a138c3330672061a137d15322c5074e0e98f9284db074c7c8426b83a63e3a062c0c51d4d09a60628ea484cf03147514265818a3a820d9c1b31d31098e0d98e9684c306cc74a425f83663a4a0dac1b51cf509760da8e7884b706d473b4255836a39d2129c1dd1c4509460ee8e20846b077470f421f83ba387210ec0c31c0107560ea8df0843307546f741d983b2378a0fdc1d91bc1072e6e981fb03963712109c1fb1b81083e646891e841b32343ae420b99121cfa103ca7d1ac62a02102c9ed04072aa453d41fd86d605f20f4c1910d46278c34f41db9f4a24747d341d39f0e00047c441d195d22bac0c241cd98ba2dc20dbcc9905fe008c18340858d7a021464a41b59cde067473841b39d1a3a3c08dc7590eb6325408d8c9c835f39f46698e7e82833aa40a08eaa818b3a6c0d08e9c8017002c7258e5a801707f406281dd1c4a073c70b81db1c0e07546fb81b5036606dc0e681d1035e002c8b0915f1b0d002e0058d94835f06bc6d141d183a236b20e6c1cd1b7506de0db8dca836706cc6ed41b583a637a2062c1dd039e030c0ea81d91c6e38e47148e231c2638547058e031be2378c0f481cb036a370c6e28dbf1b6603146d841e99ba607a46e741fd9c7639220fdc1fb1b5e063c6d841fb836a36ca0f4c6f11921077670c819f1c35073e06181db1c09030e0ee81e9039e072c0da8dd51bae373c6e18dc51b7e36cc0618db083d307646f241dd83aa37ca0edc1db03b2074c6f341db83aa37d20eccddd0006377a0eacdeb032237b20e9c1b3039e37620d9c1b7036637220dbc1cd036e36e20e6c1d1039a36aa0e8c1d103a6457c8ae8d8483a7002c6c941d1835e36820e7c1b30396371a0d9c1b7036636da0dbc1cd036e36a20e6c1cd039e45748ad8d82839f002c6c841cd835e367a0e5c1b3036a36d20d9c1b70366369a0dbc1b70396456c8ac8d808397002c6c741b7835e36720dac1b31b4a06d40db915722aa35f20dbc00b1b1506d60d78d98836706cc0da915922ae35fa0dac00b1b1906ce6cd81af9916365a005cc871b1100260048d27001506b60048d25001506ae0048d230015069e0048d210015068e0048d130015001e0048cf3001500160028cbb000d06860028cb9000d067e0028cb7000d000e0028cb5000d00060008cb3000506760008cb1000506460008caf0005063e0008cad000506266468c89194d061e6458c87194906166448c8d194505f66438c8b194105d663a800a82c331cc005415f9886002a0aecbcb0015056e5e3800a82b32f1400541579582002a0aac937000d051e4988006828724bc003413b9256001a095c8e5000504a646f8002824f1dcc00341258ed6001a091c767000d04863b18006823f1c8c001411d8da6001a086c6d1000d03f6366800681f31b2c00340f78d92001a07ac6c7000d03ce362800681e31b0c00340ef8d32000a074c6910005039e346800681cb1a2c00340df8d12001a065c681000d032633f8006818f195400140c58c96000a061c649000503060038643000902fe0038641000902f6003863d000902ee001863b000102e60018639000102d60018637000102ce00186350001029600186330001028e00186310001028630c8008813f1834004409d8bc2002204dc5df001102662b68008812f113c0044095889a0022049c44b001102461608004811f0afc002408d857a0012045c2b90009022615b8004810f09c4000407b84da000203cc267000101de12f800880d30974004406782560012032c1270009018e091800480c30484002405f823e001202ec11d0009016e07a800080b303c400040578146001202ac0a10009014e04f800480a30274002404f81360012026c0990009012e04b800480930254002404781260012022c091000901060348000807f0194000403d80c6000201dc05f000900a602e8004804b016c002402380b20012010c0510009007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3e020a0c14104ce076474282608283050475842138426099412f82551d05084e0a08eae83f7087c20f842b043207ec109844485fb00e464740d195b61ccc40584c6810f41c4837808720de109c83840879522326a03dcabb192101e603d819d193a01e404384af09a21cd408d8726819f3264647803701a2033c17e8cc507c5083608d8b1b055208341f4820e87ff00044ac83ff1931152e000894f122a23aa2a1cc97027e0f5a206c7db081914fe64b88c308f911ee64e85c508f5104e000841281f7067422c810101f511ae603846a87bf00d41ef453d8322020c03542e789ca0b9a13ac00104fe115c13a4535832201c41ac806a85f306740a2811501f5002600482f8865b002419641c9837a0722127c249049d14ce6038ad917e50a4e0ce8292876f0ed467e83b68a5329f469c8a84844f325c1b68cdf044d149e649883b1a6220e2096c1a109ca043c0c981030259148e4698009177e2ae463e433195ce0cc2286c4d11939141642c8c948a07215464a44ff906e324a27ec835192513ee41d8c9289f3215c64a44f790a632521c8c391193513d600088ea89e72c7464e44f1964a32720d6c1ad0c21034e0698c8e89df225464b44ed9122325a0cfc19f0dad13ae50a8c9a89d3000413a44dd942e326a26dc19d01f50e3e1c78c9a87270e4c64d4395872a326a1ccc39919350e5e1cb8c9a89b3064403540cd819a323a06bc0d7191d135e0678c8e89ab034464740d581aa323a17fc2ff1931009e0c7802689a70bf464c42c3800a0b0a267c4d31939133626d8c9c8997136464e44c989ae3272263c19d0e4d078e0f18c9483cb079464a41e183c232520f3c1e719290c1e1838c98860b0c1464c430186023262261c1ad18ed130644b8c96897f20cc64944bd844e325a114c229192d0ace1598c968973064434f44ad8df63242255c7031921129e37e8c90894b226464b44a18dfe324224fc893192d096e4478c96846b002430e41d984b608d47338e3b1922392c7288e3f03b2389c3718e28846b392c11a42db85b60b840be449d993a174c64e81190365126e230817c893300242fa861c892b00a40c34445888a374211ac2351ca90c6e18d912089170c6c88f442b885637f220fc41f1c19122664c803500760c0216ac2d105aa2ecc5b844879e5e219c798408999320bfc044830083631fc40d88189000a061a242cf6d04923daa240cf3d1e7e3cbc7988f2319de3c6a181c303193111fe461888e88fb1b84447447b854e136a23ccc99060e32fc1814477992a079c0ef84d900920eb2238cc03180232aa235cc09181a326c14484ae88b72ecc1de8b7088a30a1427184b2889f1aa464780d7197e034a226c2890b5212ba225c5d303bd11262a881350a2d111e3c08789030909264638c97049232544688c9087af325c119836c8447325c119822304a3071c0e2817c843b1d5c3e641dd8f361e740c241cf88ba147c25741b589aa32720d9c55707ad06be0c78656818b1e543c681848187278c4ef8184816f29fc6b48a7a801706bc22380c50366075474581b504a2087400580c3039e07747358e6d1c7611247138e5d1bf202dc64744499c0238542248e291cbe382c3748c908893388c7088e211c6a39147258e56843b08747188e3b1c85094671d82511c8a39640058e6c888f050475a41af9d8e3b1422381af1d6d111e0ea8e8704c609a412ec1411d65075612e8447046a39640ea82511c8d111e73482351c96395211ac1d51c76390a0ecc1cb1c5907560e5821d1c65072e11a8447089207540ec8445039511262158dfe888f107c70744459b9a19e46e740079ef2001c7bd44439f6600147da44379f82257c7e14433992241f455d907e886343a41ce90ea885f450c0d6914484a7452c004914c84a3087471a8253083e073c709421d84a210bc215821c885f107c708442b9bf2324c6fd8075191d05067548141192e1e7c75541db9f4e076c64e82a91f49077e0ef8c9488470b7c5f8441f9c12021470544178312067c0c34413853a0b6c13a440d8e9a1f4a204c001059a0ffe13f827487ef2de46b28b7287db20e464943eb96ee2f8c5ba43e98ebe2af4493434b8696326208ecc93181220d2073c7d10242039c0c440f7992203dc08e86fc87cf20c464941218f9a04843e843e3869a0d1c0c343e191961d443e643df8362058a1edcbf11ad62fe20fec36703f90f665b98d4b16f50f5e15384d0879b04fc2928166878f2b4c56a8184811f326418381b7096e12bc0478065030d0f1628d852319510f064518c8f006e03421dec95112ae06121d6c4e309ca061a1d5c0a7015605f2079cc910dfe03cc37d43a984e20c021d3ca1319350e962d4845d0b3d0e865418d3b15090e7e1cf845b03990e7e5b88ae319390e762998c9885cf040c173439b89ca040c259438d82620aca1c5c7b302d233740b14389993a0a6c271838789b6335c26a438595462abc65542df93ee0b7a1c1d1230bae449218dd11922360c6c6058c9a87031f5469587d286ff325c45f881511290df65708adf03090cb6559832c86f72ac454343799436326a1b9cc9511961ad440c82fa86db088c64b432d91a60cb20d3d0ff034e44021b2cce904450bd664b824505e90d8682583c5209902160428c9086bb407481941a3a116068c846434397662df219ed12906790d0642d8c94867f)) (q (ReplayFast.packedGroup 6 0x1b2e5d990f483f707ec6474087810e3262364d14104a51b1e36d86b509711b166158add05551b0e09f86c18a8e145a35fcab10d0d1af664780ab046600ac26b46ad993a0a9c354c5470a191a9662e852881bf04f406f41b3836632720a6c14b029a2dca2cdc1930b351a7e21a840a8d3b109c20a85288d3719442f081868d3330ac56e8bfc8d2f061406286958dbe19c40d74143828613c2349c415081502c605880af14f91a46648868f8db61b7c0c2468d830a0df43aa82b48d1731745688bfc894f27b434440df8056009a064c0c901be129a344cc2d0c71184e61685d50771055664a86af0c25051e0aa814709d51a1e5d98677018a1762342c5490a2d1a0e5d98677134d18a60c280c50e8a18a2092c4bf024a13fa14fc29f09d11a06017802689e70eb4172406d80fe01b20a1c14309e519fe43386548cfb16842cf467b8e121c1c655462f81e218ba333cc97046604fc11246658b8e167a03ec07d00d9189e64b82450c4d043607a810d094d198e60484fe8cc31f6c0c4465f8fba1f4232ec2d3059a19021a8c34d09a503e61a88b9881e303e407884a68cb7327408784e505c905de0bb816c8caf16bc0d64655992613f469e84fe839738ec0e5426580e615d20fdc265007207ea329c1310c9d194664d807307860c9a0cdcedb03363b72327c1870aea00c40b6464d8c3e12da314c1d10c51192e64e81b519f6132a31ac21d0eae18d2324c5d50b8a18e2323cf051e1919165ee8bd916e1190e150850c8c8306e40dd817c8c7f26ac6ac89ac8c7b325c11981310449188664e90b9063a110c86090d10c4118ee7ca828d1f2d187e270861e846308dc1188ca88c732fdc6bd8bf48c6f1d5c5d6821d0c6b03243ea40e790be039a315c62b193918ce03d89ab0c6319dc648462f81ee1372316c07509ad18ae15083868c53061439584c681cf219465540bfa086415a036c06d09b102f605f80bd0196039a313c14b0441189648689b08c47111c5b94621834e09840d5826b04ba0cf4134461f89be32a230ec863031115062a08c9c8c371ddc3bd81848c33185c6ac866f176626b230bc66f176626aa30ac6a30971184e43184f88a83137c2a084ca8c23324455a8c910d7619dc256460f992e088466e84bc824f32543a588610a09048e09381230a0907260de81c91929183635b84b88a7714ec28b460b8f320f5a2d8cc97046208fc25e41c98e9607221f6cc170b62326a07ec4bf01fa0fb22acc2ad0ab116fe2df8c94815b02a4056817c809f325404081e100a6013c06a46099932149401b82fe83c7078c66a81e48bff17142ea8bf08be706f42dc45ef855228c41d745e9913e178e3bc889a8b5716a42d5416d82ce33440b645e199360a1c1df83988bbf1e3c3c581848bbb021425645db974e1f843e845d9934e26ac09d80e68ba31e0c3bf81848b9b116422b817c8b931e445d98b708ab3327408c85d3093a26bc4d582a90ab21432180c30119ea0c122e1c89f0f0a226a2dfc6af10c60d046a284f88b7b16c42d48bf68b7302bc2b745b58b96175c5f845b3980e2fca2d5c5b117e5126e22f849a8b4f326c2c1857500e60c9a2d1c27d09d1167615084e88b37040c0b54599838607040be4597993200bc2b94595850213a22c9c249048a096a2c1c193032e0ac22c0c131026e096a2bfc233047a13ba2bdc11309b515e6237846d02f915de0b18cdb02c915d60c98197030d15ce64c82890a620bfa2b8c5a90b3d15be1228233026208b21c3c387193915b601a819702d1159e6028ad117e5159636c84b88ac72b6456d81848ac3244c27a455f98ba156e4ae8a7a884f3264548842719350a361468c988aa3327427085b90999035e64780d7198e13522a7cc9d0ba6045c286454d80e6034a268cebb1da5122e75d8ecc80d706440538071037601aa20bc34d138627341a3841683631fa40d481b0890b325c3c788c30dba223a220c8d70e850d4655e8aa084db30fc492426798de30f212ccc6d1539095e12c8256842711041a840ed888203b20e5c1cb1ca2084c1338e64834f069c1364445a18a435a221d0c521a910de85290b2834741ac0d14433a08e416a218cff7201510be7fb900c83b7076c7f040079eae001a215cf59000d107e7968f4087d33cb47a1400b80163bba18dc00b1dd9072e18d81cb1c5d0c6e7158e4084a744e41294269a26e094a131d139227d097689b913e83ab075476b41d983aa3b52005c1d500163b620a0c1411d7d075618d825d04d2098c0ec81d51d110c6e0a08ec284df05047604253a276094a0d5d12b035509b688a831a84d7444424541a7a1ca069a130d0e104c1068e83d81a284bf41e412f41db9f46076a12acfa104a9074e7cf81d2800f3da4003421f9ece087a10ccf650431099e7278e2b1c7907ee6df81fa84cb36f40fd425384ca094c217914884a7094c8a8426584de0994217914684cb094c8a741a7834e43f421890f2834f069c884426184c243ec21890f084c3069c88341a3834610cc84441a38346425a12fc25f0866421a12fc1a32129076e12f826103b63ec2130c4431f7d097e21b8fcc84ab095412f81db1f5d097e2218fbc84ab10dc7e541d383a609540ed8fac84ab110c7dd41d3886e3f22003c1d3000e12147bb4007800e3e1210fc26d043e12147ba421f800e3e0a10cc26b043212147b94219800e) (ReplayFast.packedGroup 6 0x1aa239acc630e691d0e64e81190e851cae64e81110e5520c662e895d106107a640781e8906f202c40781848c3302f430c4421885a10823aac755098d20d63ff8698906731744a982e290631b7c3fa420392a6080a417c80117e11fde5688c5d0fed1fa67ae823d1eb507563f481d5105a3b420eac1d51dd120b676d8edd19ce3b22388d011201e0d6c4f28c9a823f1c2c388818881df03bc08f8184904b359c5404277991e05f405682769013326428f827f05fd0aee64e85c705751b764048c928db31b6436e8184904706640ca8ca890432dec6a48b70903f324c60487ff0ca906ce64e81b30aae0a9c68a84ce903b094434684da83373adc2688ee51dce066c764848a902f325c057823306cb325c1b282249027326c54884dc8d1730ac3ff8c070d15204637182df14f51f3606287cc901b19dc10e48058492091427c480397660bca400c35b13c2326a10ec8cb04391fde4f087ee8feb27b45568a7a8fe72eb417947ef980a1fb2311c8bf04b5107e5c2862287d3107c1f48f2f1e623c9c78d8cef1e311fb65f98d5517f51fae36c86dd03a111de05786e309d9086623b8c9c83a708640e947e983aa3baa0fdc1fb1fbd1f860fd8fdc847b08f464746e9980a1ba23dac3c70f690a7e00a829e8eeb02e43ba47db8166028c4ae87648fb302ec57483bd051a13d2188cc5f0621165616d817d0936165218dc9d70d460c6a06ac42701a91e9605c87a480132ec4004426f84de325a39bc3ed0e6d159e30385668c6710ec319460b8f22182a2f7c5d50bdd17ce2fe85f28acb20143518564886f02ec21b436388da0d8a234c2cf08d21c6a3ebc9ef0635117e22f83550502104a110c221192d1f2e05580de8f93115c1b382a108110c061808c9889a30954268454d8a9a323a3e3c95d12b606123e2cc2917f51f066048bf68f7730b45fb47b7900e2fca06ac0d51931097e833825e85732bac15c40438cee1f32013c043004d1ed60c280c50ea21fec39940d5991e00b406a429f8af20a7a344c9db18121ffc34447a193b61e823d5c0af01b11cce39984c68f4b02cc4ec89170ee91a1e34189130d0d1e8e3ef87d28987304c261464d835a193231bc2490c6d1e860e887a08ccb06f433247a198121e7e3ff873a8f2f10dc0c2479381aa332c066468d88c611940be40e39926038c25f4437816a02943fd868c810f021c21b434b8ee60d2c654478f859232620f1c1e3192919863ef86608f0f22fc44d4783902620440c2477b92a62ac453d4779917e32421a5cff906963fea3bac3c711ee13d23b9cffb1ff20d2464c47719ff234147fd476f95621db633b89aa8c4b2aa431246018c0231ac64b476b99222ac4256450389f2350428143ed87da324a3b4cc9d09ca04443254767827204f40be46fb8df6323a3b2cbad07cf03145b840e39a9e0f9a06ec61f01ba038c1d64763811a061a3b0cc951e32121c7918f388ebf00fc193475d832e05ba3adc1d112b613d2004c8d300111d664f589ef03090d8e1b1827d058a0a7a3a7c153001a0b5c01687488e9b00b417f44819e7e120478c8f22844308a466582208b2b0a741aa85948e9305f41d580268e8f08cc0b3474587a60b621d4cc990a3e0ea2011c02300520332210c42119511cde60487368913022424481868e271c4c8574743993a1524286473f8dce1b940c2473b985a2ff21c9cc9b0732331c1c94739850e061a39bcc9b0512326c21283988de71bcc64747318a4a1cc239ac81518562ff2398c03702c90ea664c82c907511cb660484be8e5701940da472999320a24047471f980e2ff22afc4250e3d0c4653d855f12b60c42393c91712321332392cacb18522ff2391c10502d11b8e3718c908a57326401b852b05fd0c6e36d860c837f0c6c0df8c948e4330ac5f8465f89ae013426a453b9176197a28cc5190a751a4e1a980af08761a4a38fcc990512147c17f471d82ca018c0b344ab9922128469984aa8217042c26d471b86aa0a842d140918122061a2f4c8c30bd11c664a9863a8d93020c29a41a3a172110c0d381ab03464304868826104d60cf463086c88e2f00bc09e8164861730ac1854715884a3262367ce4b0395159e2fe85668d9b32642698d0106091b2e64d838f1a0e0e4231dcab10dc229ea310c42700f60f94542426f898234ec25241a38d961882043c08703450956366826e83a718ec0e941fb8c7609520edc63b03b50506366814083ab1b340ea41cb8d9a07ec0e541a78d96069a130c6cb04c110de367843684bf021c12f47138d9e428a387c6db13ee29ea386c2a1075d1c2664b848511861e440c286d904b51c1e0a2814902f911fe23f8c968e0b325c1148ccf04551c0e0a8815302f91c063cc845a8dff12047818f0c8dfb08cc09f816485d7230c3c8889a85530aa417546fb81aa32f406943d193ce27a40c2408b87a2022c0c346f999360d4c15883268def19dc5dc89a687a30f241e88ca88deb326419c803306091bce03a8c928de30b34169817c8ddf20546168bf08ddb325c09c83d68a0b325461587570a091bae62f85c88dd3158c0c288f715ed1b5e64b814b0dab09141144669866a0cdc65446598cd219640d746d38ffe201c64a81bf048a08aa368c1dd16e10c6e4008c9283b3181c62f8c9680171b3418d800b03363b22005c1d900151b3e84c8aed21351b3673e81051cfd))) (q (q (ReplayFast.packedGroup 6 0x42608484da916b326420c86088b7319042dc48b386ae20ba3a1c5d30e8522c633b80f30bb122be5e08549039922b602b88a28e371c6c64881ff04361b8c64c88a9109a324a38dc0af18ce029c05585cd19221b8c1d58c99115a11a438d895f0fea04a2456cc9b13c21dea455c67717661f42454c0371141229667f84d2914701ec55683b09143040444ec53102c90d6e1ad89e1072d170e45f87f90b85226602a80290ec5225e1388300846b10fc11a48958d6a21fa449c0f310d1224664c853109a5223e4f087c08ee31dc47f243838706223c64e9123186e44921c1c3831929223e89185d5224916ae2d483ed0b5635e45fb41f790ce07dc64a488d8bfa180427642ef897e0bbc27f457b820215ea444cef1037e3bca37fcc951e363c9c37f4887804a061a441c6070bfa2fea440c713218121fe4a78955030921ee17e82fe8e9b10943a64873884a21ca0e7c289039d0ea664c818700660ea2035c08306b201aa209c45d06de09fc209487982fa0eac145853c90eb0a24183487380660c22438c10302d11d660c2875909e91ce61de863e8d9f1b3c36ece270dc638a20dfc1bf0dba325a061c0c30a511bae3f08ff08b6b05f42c6c083075d15e65bc8d6716ed0c5620b831485f315e417c430f98121ffc32442f7830e0a1c15f42c380522172136c73905620b0c0c34129992231745d9812905ee27dc0628b75073a1b8c43882df0cea06bc4f08c9b04e62fac56e8ab10a7e323c01c80af14fe109c0b08c990512134c17f830f0ede1a0c0ab89c305522a6c136820e85870eb4161426d84da2a7a17bcc5d025221c46478c5d19220bdc64b8709100e324a1b6c10509f509ce62e812910e21bac1f38c9713ee09cc17b8c8e84e7317409483e704e61b6c64842f7815e16d2140c5910b1a0db2139cbb318ba2dc43ca8129050232541f3879910421bac1ec8c97191e08cc17b89f7073a31741398c9313ee325c11986a30c2a30245fe884509fa04140b28037193109ce64d8c99006e09cc3638c908e030d540be45b58fd2324219dc1010de10a060948c5d07ce27dc5d98b710f2a1e6441086eb07b20e744388c91156219dc34787e9050204a462e887119222ac45d98b710f2a1bac64b833b191d0a06649883713ee16d45438427192e323c11988170bfa0adc5f98c9b07da1c044d982a9065202142ee887304921b2c35e8705050219023f4c68f0ef51c066478c99084a00dc144871d019d04a60948c90839307245f8469d820212ba2ffc39100a20e622a5c11701f5074e3f481d2843f1fa410f442b8fd210aa003c7e9000d12ae2d48455096d075e64d8c09074d04a633b8ab118ba2ba41ec839d176620843758c97017202ec38089f50166323c11984ab0e8e1c7419d854b18ba02ec0598ae90dd6325c55883d91766208405c87010252323c19d8233073a12ac38e874703ad152e64e854b193210642ff433b815e20420ebcc99192e323c119808515620e744fa8ae918ba17fc20c833b0cbe122448983fd03ad17fe64c8c97191e08cc1ce8bb310de135432f8025030e0a1443c44ab991e00dc64c432987f210041d741d785520fd41d785ef192617fc2e281c99aa62fea094c1c902522ac44fa8c5d084e2a146478419193107264fa8c5d1936072434e8c8e8393072464780371931072664d8ab118ba2ba41ec839d176620843758c97017202ec38080b3039221d464d41c99022323c11987470cbe1c7406b8025030e21ea094cab118ba2ba41ec839d176620843758c97017202ec38080b3191e08cc4408c8f1562317457483d90dd6325c05c80bb0e0227d4000833b122a04a4015887f193a323c64b80af04660db411583f90bfa100464982b718121ffc5fd8c950bde075c04180fb02f904a64fa8c5d15d20f64558833b0252241c64786eb192e02bc5d98821046619dc1ce80b901761c0443a874709ae197c38e84d511061bcc64b81bf19260adc60481bd0bfa0ca40e483a7192a047c53284aa91070db420284889103204464c80370e8e197c38e84d5004a061c1428879991e326401b887890ff06fc12882b719250cee1ce80b90fb20cea43ecc9b030e0ac414183968677326433b8bb30d0626cc163833b060d21ee64c828310f3134c06783330edd21de2e98081076521d662e8ae907b20e745d988210dd6325c05c80bb0e02323c43a8233015e197c64780af046619dc5588bb302ce1c7401281871932122414182c7019e26aa2a5c54b122a0a344d980ce90eb323c057823309aa00dc64c48738de612e44078c9290e302d457583e690df109c4a986a5191e2784436c425193521ae28f8516872b0ed41d9807b055226c2132c399072a0a0c1324061993a0a9c23d80610a1921a655885d88c4f325c2fd862690bb323c01880d687cf2ecc1f3435b86b6279464d485b992e1e2c29f473b93da1cea025c3b900960eba42cc5c50baa2fe242bc41106a6102a42ac2df033a165215bc9e1056d1bf601b86fc8e6702ec05a86770f99191e56a873289033cf424084870c8d1e8e2138419084a29f44f08c9a8daf19bc3d14627992e1b5c66586268f07325445e8783030a1d441a048538cee230c09046118c22232c64847df8cde1f7c3e84851884e1822426cc631097201c2f44849839e147c032c065096d20ee35b84ac907308f425f421d8ce20872354cc9d0236) (ReplayFast.packedGroup 6 0xdc64b823303ee09cc2e98c0917820e7c15383d30d46203c47586db09722bb456e80850ed214c41868a91084a1e8c54084dd12be228c1e788e30d310f4e64c80370f8e1a94213853106190ace64c853111f2197420c8037112208cc15987470e3a020c036803b076d083e154820e87731e642b3880b101e0ef464c8233006e106447c87470e3a134c1fd83f307a61e543ba82a90ec60ee21e9cad10ace0764407880b077a0f9a197c23302620cae1c4864e861f09c4184429f8de21a02139c2731926325403b81f7061e325c5e08c99053e323c0578233083200dc26a865f0fee14c4448839b11f2226401483e3030e257c1698451053604040fe863307710ace64c8531046623e445486f0853f32543ff8c5d056e0ae4574829e834710cc82181a2853f1fa4648427380ee32546498c090ffe2bb462e8bf280ef325c14f85fd00ee06f41b481f7178232641398665191e02bc1198817083200dc2d8860f0f32254c26a80a107d60e742698099012e0e0a139c45503ed093e5588682831b232c1e9407799220cbc64c81f7053e0cac64b83691782323c0578233083200dc26a824f038a071c47e86f10566167429587490142063403b424f992e17f464780af12a6326420c823312061e641f582730ede0e741cd80ce80ef01dc127432f88aa07da195cc970bfa326448c8c8e853f324446d8c99192e11b40fb8bc1191e08cc3da8c99192e06f42e282a706460c64197832b060a1f2c2c68a91053e1c4437647b584e61154298839b0f6923b61cd818691b7325c0fb8bc10c02323c11989530cfa236c1918319060a2a4447648db99220e7e4a98c99191e00dc298866b0e3a1e641cf88f3073511b60fb827308aa3264298839b08da325c6478233178232443dac95318ba04a4335c76f0a52109c06745798c5e2984079446f83a2237a236cc99192a07dc64b8c9308da15e409c813d053e0a2c0c881c718ba323c01b80a700da1ed42378c908af3324464c81f7191e325c2bc866b038a071c160829f01560cbc34047b59932257c3da8531073609c423c466b992e0f5c19183190cd61c422bccc99191e00dc3008953192211be64c8529084e14c4186446d97822bb4647846d0f3215e41ce88e688db07dc2368c9708de323c1d58c99125e323c5768bc10c02239c4a988da925f088c165832f0d011ed64ae895b0f690df65e0895315621dec36d86df06fa24445b8492d896e3344258492b95122a8c5424929825e22a2493c52f0b4a106c11d81ac8c471fe4311457b825e15ea311c6d90c4513be2778d4d0949181e62f87b683f3181c2fe8bf3181105de09881f902ed249664b8221056602ac12841f7993a2b7446f41f383e607da0e0c12f038100fe01f84d69247254c479491f98ce24764a988f288fb22fc23e4239832a08e248cc43b058e2342204c68d08112446062890b922a1bda484c2331139241664b83ab07ad240e64b80af07ad24063bc88ff8dc602bc12d4733873a0c921e9c7510e650f2e1e583d31951017e02f864a913b00dc44e424f849e1572070c0e101b9068e82b808704be1c4c0d147178a621c5a47ec13d027207f44788766843f3d4c10f48fb827a04e42da48f9993200dc285470d8b8a05f4145870c91ef017c0da427392a62b441394763809600ee01d876291eb3b94463430d861a0bfa479cb751aea2dc21c5c1a9071523c6378859c91df04e42a545b583fa16d23f7cad10fdd0a7e160829e91db14a4648458d86e216322b5c6a30ad506960d28668853f0a2c14f817c91d730244078bf291d300dc3a3430d861a134a473c319064611e2335c427060915ae3fe86c684af19ac3e7424f849e095c2b541d39e9e074a472c3b900960242471cc99006a0ce418148e1906e0ada182c3051931237e4a9827291bb0a7427443f187e20bfa182c30719820c1246dc39d16f5236639f82028c2f273430b46259386189246bcc8f0a12326445a860910de324219ec33d192108e611c8166867b0cf46338c8f0a1222d438c48d58db2061433981ae838307042bd4835981220d2468c369083202bc20543a19552254c1d0483b8db211fa35bc6b70ac911fe461847f1aa2127a2dbcc910b6e19dc55a883a8e2302bc37187108cfb02bc371877b1921142e64c841905fd0cf664b867d193a3174468833d191e325c284850b0a0e0f5c0578c9110a21b8c38848d1992e323c284850b0a0e06fc1eb80af1922214446886a48cfb327456e867d18be1edc649467d95ba19f40df88d3192519f66478c9715ba1424285850707ae02bc6488c5d10a21a94468867c91a7317415b467d8cfa2fca468c95b12ba20dc64947b798121eda425cc5f1095233e60c8bfa91732ffc31c44c78ea2131a444c4b709660fb445c471192a62ac454140bd817a185a323c78d0ea2191a33ac675035d158647b8ad30ac107de0fb81868dbb325c62f847e8d330f540c345b7877a16da33ecc09192516de33b8ab501e61a1a2d0c7ff185618e219ec1bd192632546048698848316dc33e422f935a34b44d84225992e08bc120822484d709ac19e43838b42169465441a38706068a1aec71106b9072e36e81ca801722240058eff1e2d06ae1c181aa867b0e0c19e48cd91123bf2463c8891df52316388901a91832ad445dc673134d1876430861c89b7040426d48b9820a12fa45bcab50d05)) (q (ReplayFast.packedGroup 6 0x5a422a839b1926013c64c80370566325c2ce8099060a325c2c883d7027a0a2a182c8d7005232540fb8bc1018e05a422a839b1926013c64c80370566325c2ce823312a6302418a842509561134269862d037e04142b3862506090c5606388d702d211546498c09005232540fb8bc10736326401b82b3192e16741198aa912a632441ca88cb0cd61a1c33b8578856732645548953192a1e4445e848b07420acc30c84270dca1b9c2698625062a18740c489130d661e0a0fbc8d7178200a402785d7192e326447c81f705a60b3401b841904a20e7a255c455095612ec2b845d7818e235c0b4845519260e6c5e080290916326447c803708320b1c4af84d3082e18fc33b8c908b3b1b8c308448b992a22f43fc848a8b1b246c55a86f68adb19dc079437b8dc20dea2b5cc9111862ac44494569992e04fc40b448b992a1d2c430848a818f235c06344a582fe177c0b3823d046612922b3c66f139a18fa2b0c71d030d157664c82d1116909a63ab814284bb097413444a5992e1fe445e84a48a6f324444a876a8a6b172c2c6448b868234d409341d38ec2074a201c7e50fce32aa1e3c1cb09150e7e6488ab5192e08cc05789030c1e089c3cc824912a602f433b88b702421764486829701e20434358819f023e135218cd00709dd031e0638c5c8627325c09886d4861b1a3c3084203806e106426b40c7818e1e445e0891e818f323c5e0804f018e080c5e080291922324c1ca830c8407325440b879912a623ca0fbcc97015e326420c81f6818f323c64b8bc10052013c0638c99191e00dc0148c91155a254c1e340c78406254c554867d150a109c64b823312a623cc3cc83651926325464c80370c5a197c60a80c6860b187427e41f7858e0c14189831708161f2c0fb430d85ca0ef447985610189013e28383190f22324c64c8c8f06322f040b480290c020e7c20c830d1922248c22a8531073623e44a98403100e013c11e80cf0cee18fa186cc99083200dc298830c873f0c64300871919210c8e55686e102d50c6664b85fd0052180418c82030dc6323c1198bc102d20e7c64840c78f32326401b823312a62aa4298889112121c743128617020a0f8c30e89b109fa244c0634319992e17f43008953064600a418c8aa9060a2a4454243c7978223cc29a80b70f2a1b6c1e34535978232645bd85290a6e2a44186426599361094132452b802e004c40e42f9838a004c17c442b816602e43ad42638022003c3a741db8856076a003c00703b506ae0d5826284bb06ac12e44ef918a40ba0eac1d51199137677388c6898b175464e8c370bae325203acc9309b214d403a8663193511fe320887888fb20ec64b446d8f8e1a5a220c8370c510fce23e8c9687e311fc64b43eb8e9a32621f3c74319390f4e370884c87770f0c2e983530876020415383ba879f02cc3ba43c181721f621dcc453026a1484342439593c615aa0e0c46503810df62f2892685cb1fec323420b85ca3272077c1050415031e06380ee86ef02bc3bc84ee82d305a464e8adc86eb08f411984ec86a3224464c83470a62197c06785750206058a1a7c44117350cee35c86148567319c101428f806a0d42139c133025e05f20b4c16917821e44137cc6712a62dc2117c7f91135088e0ef804903cd084e20383f081a31d4c06841f786ee0dd43b3822283b32ab4347816a82d3324c0148169193a2b746148c0918ba2fea0b4c1d9193a326464b8029191e03ac4a98169192107666478c9d1922324c62e8add005230a46048bfd101e202c1e9837c8387254c0b4419b92b61e920b5c825150505a648d88b681db05ac65e8168813f319c29f40778336231a027c5fd04de34dc446402980ee319c04f807703ee324c0278c99013e01dc0fb8c93178203b404d8531191e23e44af80290f2201da014cb711922324c4038c9303b2325464c853111f2257c20c803709a60c341cd87c90b8a2f041178cd70be6070405686f10052070c109828e845f214c20b876e809f181c15c8c09100e19243c88c9119322b442988c8f11f20b4c4af8419006e134c1868aed07361f2456e8ae9100e2f043f5804f193214c464788f905a6257c20c803709a6188c48082330132033c26b84d50de207f444c803d0729013e64a822f19ae164c1598029009e0cbc276422f90a608bc33b8417013226b43198272856711dc056823d125109ce15485b4845f214c33b883b082e04ac4d64213849213020eccc990a6223e44af8419006e0c341cd8bc10ff2240464887f9193214c426985c5117e0764014889b0fd5076642984170edd00a664c853109a608f41e0865f019e00a41178187161a0e220a3c33b0ad903b603b8bc10f22247a075c5fd123102860e88606813f01dc6488c670e31026e57684550c0d026611981391151025e04f809b195101de6478c99006e325c1198273192630245e08077015e106426a862d0cbe0f3c04b8077192e323c0578233193200dc20c865f09aa07dc13985d319262f0404c81d91932248c29883b881331f24298889111f200a41fd83f3056623ec262829b11d9025e40b8799026204e409e8953064a0e7447c84d3059a197404c8097005209dc30785b1192209240508677024215742b480ed042603ac08f8005028e0d3a1e7cc99191e106401b8531061901de6488c5d191e325c33e80771926317415c8c8f1932) (q (ReplayFast.packedGroup 6 0x326421280370ae5167e853871287bb16a41ab85cb0b3d0e3e64d85ad07ba0e3a2f0cc9b06a617823adc75b191d1d7601a875c8eb702bc3a98c908eab2a4417f475398ce254c35c410981fe0422373c95d035d09a664d85a90d3503ce1348c9c81cb03cc25080e5031111262248c9484cb09940b346438c863272346cc9b07da0a2436543ef87de109c352448992be0b4431d402f993200bc373848902cd198664e853909be1322145c68d02fa0a2c27bc27f11b90a8e2e282a28683326429885c3050a0ccc26941e1992219dc07b40cb86822f8427b402d8312198406587d2802302ac016801080a7011c02981e08e9f20543c3474d84a2167a11ac5f104691d1e4ad895d11c1125632f8495060106b611b81ac8e87325c09e88168967040422c84b28e4f2b44393473f85360efc1d946f99936105437c44db838a136a39dc6e119211cb61ab8bf2895f279c2574727980e1ada073cb9f175e039a392c6e11921184e2de829b0c2512ae16884aa8327064c081816e8e47319c2e444f3993a114c27944d789d61bcc26b434392a60d0a390cc970ece0f5a17acc970e0e0bd2278cc910492091427884ac8e3f2b745d58b708e2302cc0518add17561b42385cc290f8a354c5f846c98d92165237fc6e3111608aa070c187075a03822dac5d30b69165e64c82d70b2d1aae1f685a90bbd1a86081819301d912e635086ab0971153e64e82a70a9d18a615386288def151430f46e990260a3417f46e7805e1c72372cc99059221ea36ac4850749175664e85d518751b1e64d8c8f1932109454d4615873a2e5a1e2c2c90789160645f8580867707f419d402783ba1852008c011004d0a9605282a486ef1b8c1bb464f8bfa234228dcc5f0c9d0e6e1cd8c9682d30b2428d410782d2323a007c00f020d0f8616483e08407080c647409f813e325a35bcbf91ade2fca281c5031929096e12d8c9685271e2c149452f86e2071c053806c847708ec297468193ee1a021a8c351192d1a8e4ee86b685f3003c17c442b93ea10aa33fcc990822165a314c5d30761185e3798c090ffe19fa0c0c11b03021f4a2ffc39d0c51177664e85d307110ff61fe82d1193115a635188d7051a075a1fec95f07fa0fd464c82c70bba325c63385c915d22bac39f8add193a174c648824f0cee230c154876b146615a22eecc91193217fc56e8c9d15d62ba432e82c707ea10141fe840712be1a3c2ee82491186183a2eec24f05522ac433b85d30bba0ebc51986168bff317432e8405080e0b543058c8e8ad30ebc0428c911186185a2a6c321070113365e08b78899332742668cd909910e4e64b86030ad10a1e06d854c81c30a1c49640dd8de601cc1d688888123125c0818493072617fc04840db81ba038406d83ac8a9b21742a683ac8ac7114c30182dd0ac51b0e64d841500e20e42345cadd0d151ae6370849f956202da12dc49f1aa2096a314c62916e91ace01b8c9884eb0a8413a46998a4a23a201dc5ff00760e6234bcc990a3e21d2175cc5f05d51a2e62e8bab12a62082343c47308ea163c48244e789ce1ba2340c8190d8d0aae3ff8c2b0555155e64e8557030d0a4e40d829285d32aa4174466f8e4e13d2335c8070e3d19a614488488cc71cb46494485890a324a32ccc970f2214fa242cc910bf217ec64b88070c02216c24282df0e31193e38c879b0f3a0b7a132c58304c9191e16f868a8c6b148434e408f8bfe023a318cc0713da1c92297c4290a5d18a66bb8b728c4b09f416088dc8c47323c212865e81871f1c061438d992e08cc1c640278e0e009a240cf0d0dfe3ca424046199552254c48d89a68c2f19dc3b54615877a2352026c203009a05a22f2cb8516e5107620e8c8e8bbf0b7c62e8bf28b031fe42c045d7902a1c822e1c16d0e3a221a2e0c1bf100e0f5a2cec2b10725157e2af8c988af30ac42c188708ae314c464c452f8a5e195a2b3c5250d85158e29086c28aaf0eb414c84cc895f30142574537992a046422544af8ac62fca032c065095d0a961528754845f22fc117452b8dc2170a224c0830891146e28d833708f113c635d8c94878b19a41e28306856f201c63182b689db201c6048374898320543dd44bb831e0742255c14b0c06145a252c8070f81041e07f81070a5507b60f6866889172ac443f80b680c332742e28060889b19640c242358b8208d2224cc950b8e04640ef43e18a4a11221d0c43b08150e6e403889f06a10dd65fb8d7917e50d462768d3709810cee478817c84272bb45b8404f809e14c464c404f991e013a0b4c03708321352027cc9302d2013c64a8c99006e0e6c64888bf0ff2277c4f18c670dc21604252416997823254027839b11ae05a40148557191e326401b8c6719261fe4604873b15d22bac46c873f0832084c19d87a103ba0dd41a887390ce632421cfcc63111d0e6e64c8c8f009e14c464b813102fe23a219ec01b003200743274169867a05a217dcc97015e18f2091c16d0e4620e207acc9d15ba325464e8c2b0eae0bec282863501ea048a18ac55d191d0c1645e8c910dc219dc1f085370ad5013e02789e08567244c45b404f809e323a0a1cb7b064a1e540e8404f8286013c2988c9882870acc64a86891925048e278814302460622159c02911ad094e318876a83ef1c2c0cf41ab8d5e0d02063c1ab04a5013e47388d7005232540fb8bc1018e) (ReplayFast.packedGroup 6 0x324464e8c970ba60c3c3c884530d5a046c4618042803f007c12d8c90803f007c2b18c9c803f01bc64e854700a2323c03f8c911926007c64c82c90a3e0c444eb8c99059231744188aad057215ac47581c9150a28c43ac828d10a101fe028806f13ae324464b879118ba2ab403f853e80a332440b5805100aa0f2464e854708a6174c03789e119320eec62e82a70aa2198464780d3193232742a384530a9e1214209810b02a6325c191865881a7324c15c856b09ba05a411b803901a61a54558881082d701bc4f08c990a3e0b240408c9d0ba6114c2a382a70aa2198431488a3087210fc647816b04620c446478c9313c2326462e856b0c4229ec37180370cbd05ae62e816a84b7325c633879111861b8412d8c92846f08dc11886dd087e12621ddcc5d192e1964191c8071925054e0a9847e862314bc20987030d1905ae64b865900ff1b84188406f9922327464d83bb08a6174c15386d700320ac422f85470a9e01bc0be82db0a420fac647406f8102228c64d806f06b201fc193842713da05ac19186e3192e06ec26c468d8bf6117428b4625837e06f44698c9289df2d7c5b08b5d169a0d0a26eca9108321a920e7c1050e7a16a40e741238a62048a25ac0330601018e34c80630e6112c6051887f1175121e55489ef14f50dfe64b86e106fd0f1e25a8cf509610c3e2438c9c80833244370830e807f010401f41cb839623d426e882d078d10be80484ee83f707ec217461783f63fca306c7e1085d07560ea8f1089a3075478941cb8396134224ac49509a90f161e28c98857b0b2415e442398ba108a2a5c7670a95167605d875a802b0054312459b88a61832145c2c1051515ae6b3859c83d71ddc0f5451985ba185a0a8c9e10f1503fe230815101fd12e636d84b886270c4c64b44f798121a3226dc2c509ed0a8e1ab82a2895f10642cd448188ca136a1f4cd670e8d0b2e05c84ae825f06fc37f40118596004207dc12f01f505a63c98c8e828b05a464c400f828a003a1dac5190db90c3e2b58c9085070aac64e4007800e3f420edcbb30edd01de32f802505060c3a005c2330ee9001e00581db000e3adc0a081d51e063c4424086cf00ed09563c883b48017001c75b814103aa002c1f48f031e21001e00381d50d9e0952003c00b1e063c441f480071e8e324c1e98c908eff072c12a4487823206ca02bcc951e32121c02b452b98ce14aa152c7f9016a1dfc39782a48b070a1423c41938a62064a1aac3550b050a6664e845305311eee3e38b7c8f6b01b40c347a5847a08cc1a847a185a61e820b8c171041503ee08a80fa8f4708cc10147a1882a0b3401b82768df3345c1f5849a86db1bcc1b643eb99320a241f5447d87c6134a20ec723020615da18dc48518be13b200fcc8f155a27b45758ae90d1e35ec00f81d10f8e11b40628831150e00e423e80af083a08cc32f401f901e1f5c379831b13da2bac5748d7b003e006437c87e88d6b20dc18d459d96ce1d1a2b0cc9b06ae1672141c2830a4a15822b4c1d111a503d664e8bad01e90ece2b48c9a84a7324436d86b504a501fe03f83b28f17317441a478785a217e428b478383fe0e823a8c2a9122a0f9a1cfc2b71af20e7a36bcc9d022213940da454b8c82152c0be46178c061a4a15fc7df1a821b5a15ec2890a3e114c03282bf04e221ca0f5c7510579025e041861703d502561c88397012a025a185c2df0615131e263818485670ef41594779983a22e234ac79512ba1a523bac13f06c91dae12885fb0a85093e4a9824e813f027c64b474f92a61d3a3b1c5390a8a32a23b0cab10e1d108e61587ff15ba10dc21144b993ee12e2335cc95010222b40f2450192be0e7428083d88993245c3ac4431959619aa14ccc9d0532138c264442f885e10c43b88ff08eb72ac448a887f134d12365dc880c81db123424b80ec813f1e4404f474f849e2ecc09d876e89d30b3c27445e3917a178a26bcc9905ae0faa1bccc9b06f22a4426b472389aa022424a41a98aee058c0d488aa862706f4189471388aa1992388cc2913b62ff236ec23f048e32a2360c7910725170e26a865f0b851ae664980af192e1b8c64888070f221b722e8cbb312a62dd2085c2c902150ed65d9891c80af3c9c79e40498092015c1da40439766010a2d1c95d0bbd09f664c80a707560a5413e86088b37109464d842713c22a022c1c29d0b45101e359839d193222941ce86b305fd0bf64a9872283ff07fc0578c8e83ff07fc648421592a61c7a0ffc1ff193a1c6c64741ff83fe323c05580a70936085201ac531006908566338953042907fe0ff8c9084371e445d68b7083ff1c4c0ff821b05fa32641648c6315ba257c5d6882085fb326417e8099191d0bf664c871303fe0b141d58c8e8437327438d8c8e83ff1c4c4af840718c607fc10d821519321c4c16783ab191d086e64e871b191d085628d871e806b166c2c182b1006a05b20ffcab10dc61c4c4af840718c629fc213863b13ea086c10a81ff033a0b7c3ad86730e1e326438882ad0ec21a5c0ce8c990d72326c144863b10021c3c2e8874f11aa325464782fd021219443604761833a228417e80268eb7327438d8c8e8d830f8c366456b8cee15aa34bc89f19250a8e2d482a28217147c36040ff81fe042a306c51f0d0917fe64c8289060e1a5c2ff42f195d60744178860c8e27323c3ad8c9b0b97))))) (q (q (q (ReplayFast.packedGroup 6 0x80a03ac23d0afe13fc09284bf1192057c07785d504ce1d02006c08d193a174c08c8c9b013615042ee8c8f0ea630244038c5f0f6e0da41be800d087a10d403a81330056022c09b83a30aca03a40ca8123193101d63a98c8f016a0df41b481c1193a04642cc817d0a6e064412181370c3e060c105400d99361d4c62f87b706d202340e0880718120b6c64e85d30232026c2a085dd191e17bc018800d026600ac049809d0f4a01d20cac575032a208c30f838303e902d664e87c9193102760ee83c11932106429886f105fd024e64785f3016a02e4384407587923262018cc8f03820da42e983af054202b41db837d1936302438685990a6e13640f18243049a1bcc04e83cb09d632a403a8813051a024c0f98031112100f6648803d193504de62f8c9d026e1d4c64785dd04da0ef464c879b040509b662f85c884071e941df413785420ffc0008bb30da101d66478075047a326429880ec807b1d4c64e83eb007a04da0fdcc9d08aa11ea0d1c8010e5902360468add11bd064e64e831d214e43640fd80d306ba068a046cc95192214ac0468c9b191e3274101871b04da2bb45688193193109b60468c9104060eec64c4193991e04c4119833d193a109401b86230a62064c0b685c305ee0cbc14d85ad0b5e173c136834510450eee64782330262327438d837f900e317c29883f30776200438c42039922201c62f820315d62ba43844203993202344038c951922080c62f83f3047a0dfa1f9cc8f006e32743e4853119360d4c2bb8101015a0aec1dd420398be146c1f9408d992232542958c9519221d4c64e83eb081600f6647823302621c6c45f88071932106401b8203020e064c1e488a90a6222743168723000a0a14378810509a60dac01e811d0cc602344308885076e047c03d84a0881732443a98c95026f201c62f813707e5100e119803703250fc66478037083209fc08180ad0e45099664d803704c909be3c2826e87d719dc64842bb991e1f2401b827904e5051e64c85310d42326c14485cb082a0d4c34d86c3028d065e64e829b09c6133a076cc8f1932106401b83fd0839022e64e81190a820e2415d86d7070e155401480ed032e06542ba808b10ed0f263e483be826f04dc64e880718122784324809b07121b846478c5f117e0e542bf81dd000232641dfcc8f083200dc29888a9015a170a1ddcc9b191e0cf435082b1193a00dc212889d0e6e170c34d809110b20a6c2418386876b326c1a983bf0c261782069cfd101a50d8e038835a86573274229865106550b6640382d8860b326c1ab8425006e14c4182833d0af106ae43181aa80ff0d8c03f43b3895222721d2cc99006e109414485cb19fe224211bc677192104d62a484670269032e35780ca826b04d411b439988aa0e6216ccc5f0e4d054e64c82c70672054a00bc80718c618c200ac357002e118c00a41f583ea0b621ccc35f0b52199202ac055064d0e4e2d684b68723326c212807105d5034e7ec80d2861f32742e9830e8647317c4f0883481a7185c06943158b3e4302061cc990512165c061431188ca1a72184c2950a2d0c1664d82890b520e62175cc9b051216a41c842e195da1e642888b7085bb14c464c42db93c22ff215bc2890611090664b86e107e1075e29086a0829f2eac30c412b993a11541c4409f8ece027a072c3570da902ee64c848505a2147c1498c9d08ce0b7415b8bb305b60a2464d89e1051a053c05c80bb19261ffc6048c8f015e193c43f8c9100f618cc33b89a70256241c0eb8c91119629945478a8914c603945fe874b184e307417041d783ae1bcc12042e188061f3a16ec14f05a20a4c64e8485192e0ee45d9879106090b6e647855c829f0a4c64e8c9508ce25440a789e1062a0f0415487510cc22ecc16e414f92a20a4c64e85c7090a000464d835f0b520e943898599192e053c5d9879105b50b761b482d1193a119c2428c8f08321ae4360869f0816010421e8c97037a19942d8838285b7010464b42b782961a120a7c2d7029e166a14cc2950b350a4e5dc80b9192219dc2ce4291884a13da12dc3590e0109063d18c8e846f14943c3416b9932061c138815282173274272810a82a7106425a410b8222133a069c319085e1dc47f6407f802205f2028c01f00a218142fd807f193627842768c9280ff324403f8807192501fe02881ff042e01fc370810b01a61a5c175410b8d92323a069cc990132323a061c17d093618d203fcc8f05c2172a028c01f192601440df81b9037606f416d839f1936034a028c051003e2b72028cc8f0186014403f8c9b0216007c119813f0f2227840ff822d1922092412286710522319c05980a3014a1e3c5d68c990a3e01bc4ae87bb08da29f401c87b11522170a061cc9300a201fc64d82b713c2007c6478c9119361e3c63181ff07a604fc29082330d1a326403786fd006e018c08284950526109c1d980c282171b84648407f992201fc0358c8e80ff01fc16d80d38b96323a03fcc9307a6323c04c8c9880df3264199858280a3014428c8c8e80a3014464d89e1003e2b74649806f037a181a037c01f00a2326c4f08c9315ba01bc1b4860680df323c119813f0c0601440ff822d05ba326c4f0801f18c61e0c276840f0836117412083b480a30e4c647401f80a232746488563193a0a9c229801f0ba6151c14c86d71932323c43783a880a3) (ReplayFast.packedGroup 6 0x324464e8c95185a22fc35d84f9026e219c09680e080ab01cc02a86fa83e70f4c64841ed9936109417541e380660ce426941d7888a075a0eecfd10c19075e0d390d104ba09840e041a7a216069a0e0d10b04d506de264818480bb13941e3805d0c9506ae3d08c8e826b04d464b41978262100a0cac1ab1929029605284b0817302e42ce41298bd604a2049c093192d064e40784b883070b141aa417b82721202059c0b30595057e1198652829f0d3464c414ba216064c0e98f031e1902a63fc80a906ee02b4139823d113e22a209bcc9b082a194209ac89f0f0a0d4200bc01718ce0952099c531056d030e36c822e802f030c00b800d0bf20b6200bc00d002e04cc0068c9d08ce0b62099c0c31932003409983e1193a08dc0a74133801a04d416c4125807211b2066c34908f1030e0068c910dc2254c63387f480a306e422c857a801b014400684530186326c6048807193a0144576800d019a052c4f0839f06361cd423a84730b1e32541228c8f075608cc11640c3801a014468b8c8f019a030c035849b01d3326414484d6818732740618c95054a323c028800d08ba2bb463182ab0bae0b7c0c7849b00e20a4464c40c380a200340668c8f018601ac230809e818703346478233193a201c061839f18c600340288aed029632541558c2b07da22cc68b82651931030e028845d0019014639280cd001a030c0288c911562254c07483e70cee0aa427789a681d3201c0618c8f01d203340ff800d0ade06f40dd839f193615bc0dc809e81d3323c066800d19222ac46318485040203a464c84af07a632640068c9d0a92196c06185d3019a052c092832b0132326c1ac809e81d3323c06680c3001a1214403839f193601ac10b80e8825314742d78429035903a62bd809f813e3262061c0c30dc23242061c0c3113e318c40385e31929030e0748c9b001a03340a58c8f03ae08cc19e82b10266030c64e83b91932026409440c3801a03340a58c8f03ae03a464d8233067a0ac46318c95185632642e580c3013210941448363052904ce00680cd0296323c0eb80e9193608cc19e82b1042e04cc64e80fb1932172c094c42505ae0a5412d812882670034066814b191e075c0748c9b04660cf41588c63192a30ac64c80c30b9602642128801052a04a6038832681e7094415140e9900e003463189e101d20e7c079856b0c763242092c00d019a201c1cf8c63111e13140798c8f071227840ff814b046614843928207084e1acc2e140f3801a32742a480cd1932147c25540e9992a2784631800d192203a42448c9881d3003424283b906463272061cc9b084a00dc4038431051216f42b986cb059e01c406140cd8126324205ac7f9117e15fa04fc2950b9502760f6827081370a9c2da40938f22319c120407b80f610ec05b408d88760b1c42b408b975a03ca029c2cd00a501d609882330609004614881a2801f004464d842506ae0a2c007826880a700dc298827f0a15003662f800d0f220852006c00d011a127457688de807b0a3c64c40318bfa0e62006c95318be003456e821a8057257c2e5400d993232441e98c91001a023464e85d30232201c62f802b0f2200f44038031011900f62088c8f006e1e94039865f019a1b8c480859300a500c664e8c5f191e1e9401e8cdb0f9222a40568030807b317c64787a5007a230c47f403d991e00dc15d816c806315d466d8c9d0ba604640cb8353193a174c2ba817b0bba1cfc22c8083053e1732015cc91011a254c00683eb025214c41448ab112a621bc62f851b0ea632744038c8f006e1e942bb82790206033c2ac8aed08ae027c1bf400d993627840068c9b011a324464c8c5f0f0a0e6c647880700561fac425402b8ea6106464e82450136174c08c87b70a6207e41b481bd0e2609bc5e084cb09220ff40db852b043100a64a9892a804f2f040cb400d993632440468c8f001a0214041808113c2009a006cc9b13c20032013c08d193a174c08c880718be026c2b285dd0aea00ac5758ae9004e077401c87a502da09cc321862b05ba00a424b85768057327404d8753011a174c4038c5f0f6e07041b4837d016a05f4139802b011605b4154809d0f49003601e8c8f193632443a98c09011a32744038c5f013617740068aeb15a21fac0188093031e04cc01581d10aca03a403a84351a1610f464e85d3023215042ee837d01160e8c0ca8123193101d6252807507923262049c031192200f400687eb15d22bac0468c9b193a323c3a9880718be024c62f8c9b024a12946488753007a00343f58ad115d632746478c09100e06442b280e900ea04dc3e48c988127009c0ee80390f4a164c29b8093191e326c3a9813707ca00fa09bc17d04e622a464c4125993632443a9803d001a1fac5748c9d011a201c62f8125193632443a9808d038232740c8817d0f923262092c1dd0b2614dc2cc80938f923262018cc91007a003456887eb15d6023464d8c9d0136323c3a98c09100e317c018818f026607442b280e90126129403a85dd193a0f2464c4031992200f400687eb15d22bac0468c9d0ba6046464d809b0a821774647875307d6201c62f8031094a04940468c9b193a32443a9880718be0dac1b3854b0e1104961d785ef054204940c883bd004e077401c87a50b2614dc01f8a9106f5049664d8c8f0ea6201c62f827312a62ac44d38c9916b6)) (q (ReplayFast.packedGroup 6 0x18f4112824b01aa1dcc1a585ad0c99035618c80bf04be076c0c5834901aa082a0a3c8df15d2074422386950f861742050c08f01c101e60078c950ffe01e40508aed11a5028664a80791812051c0068c9d0ffe325c119813113c219241c483c9193101e664c8c95001a0bec05082d100f22bb446f4079801a0bec0a38c970262240c03c4147828e3262050c00d1922003c3ff8c97185a1aec07084a7014220145748aeb10561a4417841478832003401b82fb0492325c0578c9118ba003c64a87ff0466051c604862d0caa234c4478ab1072a2ba457581d1108a1a4433984ac828f0fd462e800d0832326c1448c9705f6092c0988903015e327464a82330a6208ec0a689f513ee051c5688148829b14c464d835308320b3416980370ffe003464b823302620ed42d3816f00b209da095cad1025505260d582870965051e22382d480f301e40a34137993601cc1e18396826b30243ff8c2b05b504b603884f6825717943c48c070bca1e042ef40f995a21792076c6df03a1004600881bf0ffe14da06ec0dd10f9039e4a981db192103965748aeb0fd1028e62e8423086e2eac05187890f75038661680c281ab0c7426f84e10c3e08c4094865721b2123c06a4009984a002206ac31503ad030e62e89ed039102964f68c5d15ba1c2a03ac68f0fe9003e64c800d001e325c098803700ea08cc232846302da0eac0bc838c80eb254c061800d192e02942fe860100ea324455880b70dc60e341228c9502a1030e0068c97001e0294300807513c232441f78c99006e32742e28233026204ac298867d0b8502964a98075001a003c64b8c9904660c4c64a8151193a171464889e109ba317401b867d0cbe065c197409781320a2a03cc037046604c4484816d02ee124c0b84075801a325c0078075193100ce2d281ac803b1b6c0f4400f801a003c64b81bd0c4e0074345400f801e007464a81508037313c00d4029886e1e5c3478078801f003464b800f037a189c00e868a801f007456e8c9b06ae003464b802918ba32641c8800f084a0a2405a85010de900a664a87ff003a2b7421b8c9b06ae32445d58c9903da1bcc3458c5d1562254c34081cf052606143478447018602943398b7d121e1b9c30e87bd09f500760148c9d003a03840068c9713c2317433e8245012e32440198ae915d61fa464c85fd0f920bd2019c953001a317400e862717662082014cc9d08aa03846488c95072a1ffc0068c9713c231744a98ab1181232742e280e501aa17ec2fe85f10bce15f41f780290a5202b454781d105b620846138c1d17822e7c07382af01da036c01940ed93c2326462e89530a5230241c383c709960aa4082811b107a0ad4505842b0fd10356070800d192e278462e867d003a08cc1134097823217142248371012e14f2019cc9101c2278464c8c5d12a614a43ff800d192e19f464e881f0a4e1bcc082872f01aa05a417c87e9006600041d6852f02f903960708c91072a254c62e8ab113c232742e2800d192e1cf45c28ad101da17ec2fe80e50bca02b41c3878109cd03b60068c9701c2278462e867d15a2254c5c2814d003a0f5a072c2a912a6107c4ef83ce81c3326c64e801d001a325c15185fd0c02324455889530e1e03945f680e081cb326c64e85c5003a03944a982a30c022ecc41040e1815a074203fc2590d8d01e633986e6803b326400e8c9d08aa003464b81bd192a33b42e28c9100f20e544f0859118ba16145748aeb03a21fa40c787c90e9901e600e8c9d08aa003464b81bd192a071c0e28c9119360d5c1448c5d17da2ba457581ed0fd21bcc19d8681097500763be8c99001a325c0de8c9518ba01fc60489e10f3e254c64e88af0b0a164464880ed08aa071c0e28ced01c20e7400e81c7037e32742e281490e0e0004150840904ea01e43f4401d803a237a03fc77d193a326c0068c97038e071407c807f193103e664c8c9d08aa254c457865b18ba326c1ab800d192e071c0e28ced19221094070828904d20e7401984d3029e076a076cad118ba2e144a9880281c3254c1fb814d053102a664c8099193200dc054409d83e20272054c5310151030e21b87c7088e00c205ac1e3193102b636f855a8153326437180a707562a04160827f0ea9028655a86df0ce613c2047c83103a1015636d848680631a3c226401d8a920a54435401b951e229c2614017970a0e74047400d802e32443a988070f22003400d8c911932014c01b853118ce1e942bb8101015a03b2006c8070f0a227c00b800d1922326402980370a62006c20c86a318ce275c09a84770f4a17cc0cb80a1031e1c8c20285b8803700346488c9908322ab43708c67192a1fe429588bf0d7616042bf8531006e014c05485c3095a0014336861d185a140a00bcc9b074a005c0068c9112a6163200cc0f90c29005e64e801708a62bb417e401799360e940f980170032006c00e815f0126324200bcc9d001a32443708c6313da005c018871912a6326c38a80b503fe014402a83ad0ba60e1c15488b680ab326c03980550d7a09ea05ac0931921015602a8c9a8063201c64a8c2d117e1aec37784c109f22ba4575882b104e030c3ce82f0802f00344f68c6319221c6464d8c9d03e6005c05a8c950062024a00bcc9b1922318c00689ed0e32327400b8031012502d637080b50b020cf200bcc9b06be005c2d48807001a) (q (ReplayFast.packedGroup 6 0x147c07485cb059e1daa072c2cf01c9046e2ed87d10fba1ebc3d4852710c621941c285d8819732542fd8007046604fc0658637124904060bd8101023605bc3f187d482e709fc02740ed8ed2155a073c8df01da039a0b8cc9115622ecc37188110f2a009a0a6cc95192205342468ab10ffa24420a6cbb3192a324446585bf0cee02e412986be826f32543ff8bad15ba30ac0a683730d8a072409b882913ea0874263416999222ac42b640cb992a1d5c0c4861d1922032c64a4127992a049c4658c908197232c06540dd81ba24120afc6e3093e32420a8caed08a60a0a0a7c761030a186c33a414d992a232c282414b89ee0db423541498d1e122a0a3c0810c510506211877d175a087209bcc5d0f1a1e541854135975a1df41988c07170a1fcc3dd880f0b4504ce3208108826331743f4412f98460cb2095c8370bbd04661448531114a15ca04ec09d03cd045656e88de8227118c1b784da821f154c123823481f70924461860e81eb1e3415980c481cf31743bd8bed11bd03961b78274815302bc05440e19932040425183f080bb017464e409181220ea206ac5fb01a9030e0618c9881bb06e44774009956e002200dcb890035014e0298c9881ab119c05840d386421f4201dc03b0265003e60487ff001d034637484ea818f0a3423e40c385a619fa05fc9e911d5021e0ca8087031102c6164856681470b9432340a18f1a034204fc7ff180e0b942ef408b8116327204dcc95119603d2009c09b0026016204dc43b0f92026a04ac9db0f89024664c851f05920a141998306810f1fc412b407b97fe233a03cc79916e101d65d9877d057d00a6568802880e31ecc19240598f92152a02bcc270a4500f65d98ad112a6317401acb8505e500a65c2877d16f1009e4588c90802327d4299400f985a00a2006cacb0269001e0038011001a2b74187400d806a003c01389e11812004462e800d192e001c122823302620fa4469862517f61fb4369812f098a029c05880b7192232642138037032e015c111866b022600f202bcc990a6209c44488301050a0b042ba810102dd014635a808e807b0a741d540278022326c1d2401198ba003464b82330262003c0088add004e278401e88d2804f004456e8c5d001a325c11981311936009c03983c31932109414482910ca20d6c0d1803d8cfa1b4a013c00d192e326c2b88953193200dc0cb84250512134c1f181db1921004601a8c5d001a325c1198131001e00444f0867d0da600f46484011806a317464d8c99051210940088ae915d6009c03983c306b61fa46484027993632642128037051222440068c97032e0f8c0734011993632642128289193a31740068c97000e0914013808100e6004409b4027993632642128037051222440068c97000e3274028806b013e065c00785d3023231741f188df12a608cc4f68aa9018619f41618a31030e009c4d84035800e003464b8245046604c438280af193200dc32e8419032e14c4391402993b62fda003cc9500522b740038c5d026a326c1d2402998ba001c0078c9500521a243ff803511a62ba45758c91072a1a3c2b487c700f6015c0c78c9d0366043c57682a7070e04540fe88e502a5015e55880b6806b31740078c9500521ffc262888e8053326c1d28007801e32543ff802918ba001c01e8c90800f326c00385ca80533264003800d192e08cc0578419006e14c40cb8722800f003c64a87ff001a325c119813118ba001c56e8c2b026a2fe441783ed0ae200d40078add185607244fa89f70146111c3e18029192100d61328c98804702643784007801e32540038c5d0ffe008c2028034804700f46484007800e2bb401a8513001e325407088de800f326464e831d2046326c01a851321b242e462e895f001e32543ff800d192e08cc0988f47006e001c21285310512015c64d82890a62003464b8197084a00dc64e80350a2631744af800f192a1ffc1198023080a00d2011c12b00b22ba45758c910d1e1d843f48185088e20045e9867309a606bc3df87b900f212fc379802280b3003c64a80350a26038446f40579d6e0cf4484809902da08e40a08f030332075402b821f03ba0d7402c8c9b084a17dc1fd86f100e202543d54059a0be016485380a115d22bac03a903706c210cc0438443034e031c0e0826121a2220412f80bf01a6074c78681cb02fe05cc726820b0fd2200404840a1992a038446f407580ea324203ccc9b084a04dc06e403598ba257c0078c950ffe324403c8761014200f401a8aed0a1e237a01ac035193100f646989e101c900d6811800f000e00347a38e4b0efe00f475b81cb09a2015c10f8c9100f221bc64a895f18ba1d840508c9b06c240dc82f87ff192e08cc0988531013200d402c814b0a120b5c167830904b61d7c48240598a62326c0068c97046604c46038ad10766068c132403d801e326c1448c9100f221bc01b8c9512be31743b080a10a6201640068c91193614c464b8197051221bc64e87ff180e2b440d188590ca20e240c3803d01cd01667e884d3028e14c40068c9100f221bc62e8c9d192e08cc0988509059e035433e83ab100203ec08a80590ca21d7427940d59fca00347a38e4b0efe003c64a8c9100f2257c62e876101423c0c0ea8057043e1bac85c8c9d206e326c1b09023000e07741ae843320be429c043823b0a6221bc64b82330262) (ReplayFast.packedGroup 6 0x2464880150a6200dc1198099004a005c6488c990012006c010801513c2317455680a910620e946048531006e08cc04c8033022600c44af895b005e20dc57582db144a0de4068828d0de6113c181847f00720c5c06f4031802a278462e8aad015200dc119803309ba1c3c26a865f011e00e41a08bc100f100964a981130756327415384550b8e1da44f0803309ba1c8c26a82c100720c7c29a4019992a0e544a9809902260eac00a89e1006e08cc62e84dd09aa197c1a08799156202b40e88bb30399000e4f08c5d155a02a441883a51812326429880370466137438787230c5a135432f808f19fe0d044488799051a0a140e684eb030e2f040018025052e058c22084970cdd005600a8c9a802f254c00d8c910032005c4f08c5d0ec22ac446f80ad03a1005e64e80090b8a1df422a80210036317464c8c9b084a16a414483570062257c00b86f50ac201740308ad1099900c664c8009004232743be801b18ba03e43be8c5d0062174200cc01b19221df400c4039993a07ec08780da8063326c14485a9084a11541ce80b500ca1582010c009003632444a98c5d0ec2039c62e80550031006e64e80091932035462e803102be27846048953193a002423385fb1932147c1198037027e002c2a186670502071c2c481c50b0a0c2429c85450042002462e815f0bf6150c0e38c99038a0a5433382490016325409f85c1006e254c0038bb30efa006c08d867901ca1d22010c6fd079a018c027817300d20a341448285092e098c1bc85c30042109c3108421030e0b8c02487448063327464c803719361094004803105ae15ca018c4670bf6324412782a902f603ca00fc86d080d00260048c908023040c272805f02c5003e082890880130024008800f13c2317415c88df15d204c2007c00f19360e92008cc99001e317400382c90a3e00444f082b90ad61a9403784dd151e2a241198037027e1824404828d007e1df401e89e1181231743f68c95003e15ac01c87f30f861a52008cc990a3e003c64d842508be014464c8c9b0512109428f800f000e1df4008805b12b62d9c41b80311932147c074842505923174035801f0df2215409a818b0b56065a018cc950062026a02dc007001e326428f8c9b084a0a240088c5d00ea001c3be800f1936117c0948c990512109428f82c918ba01ac00f870302822b7419885ff028a03a437286f9066a1654320869502120b7c04881c900e60e3c04084c50dba079402d81ef0bea0f1203acc95026e1ffc4658c9d08a60a9c0188aeb16ba074416f86810de619dc27b82ed0c921aa2028c0990dfa08cc01b813f0756040c03b403f81320eac2e1403d95ba2ba45ae801f0d1e325405b87ff11962acc33b877901a500e63be856b13c2317415c8c0917f61fb40958c9509ea007c5888b15025e01ec2a6403183d61ffc21285df0d56027c27b80730579004634a86e4801f002462e874f049e2ecc4a98ab10ec21dbc008824f055231744a9876115623264437851f001e30244f082b902be0524056800115d2242c2b48bfb0fda32740df84c5192a114c36b8233006e04fc06e85130e45003e003867712a62ecc64c8c9b00621df40078039192a2ba457587ff119604c44348bdb02a900e664c8c9b0a3e001c33b886f12a62ecc3a78c5d0efa200c074800f192a1ffc46580750c3a02e443488ab0f4e1eb40a580fc8063326c4378099046600dc09f85730a2600fa008c143022a237c5748aeb02921a3c1078a7f124205840ab807e801f326428f800718ba03a4144886f12a601ac24d800f193a0cc401c80310a2a0b3c0998294801f326428f800718ba03a4035849b0512093c154886f12a6065423485d3001e19040be823f033a03fc08b82210062141c286400f9932147c0038c5d01d201ac24d803d02520a244a98bb30ede093c154886f08d2174c320817d033a03fc08b80310a1a142406680c0801332440088c9b106200245748050801300441198c99006e003c62e8c9b155a20c400489ed05720fa426e881109aa197c052877d003102961a087990031003e0048c990a6200dc1198c5d0022326c0078c9513da0ae4052856b1922327422982c913da31744188aad09ba20442e987690e45002600380091921004600883a4803331745d989530ec2023c5b84011800e3244004c83312a62ecc62e88310012093c02a86770ec21dbc48981d102ae238441b834300221adc0b0815908e21b1c29d8018817310940a8812d093500e628f8bb90662109433b80b90d1e157c37c8039029e255416f883706ea16ac603819789ee01cc394419580d611a43814167861a3242008c9ed040a00442d98adb0d1d030637b83930ec500c63b08ab10cee00c4156890b0182105c347814f00721b3203bc167059201dc26a418b86620b7c1ba403f859e00dc14a803f12090626465884f05d90616558870f0662242c0a44031956200c4485861a82ff020c225417b86de09fc2744031956219dc1988bb9081a21fc05c89a700620cfa0bccc1d0cf500ce216852d0bce00ca080c139020105ce22e85fb038e09440b9830880ab03d44a9805482db19dc5d988cb017a176430e86af03c207da00ac531006e08cc04c85a9051210941ab801507221d9c160816d0e3a00ea017c7c703b206442138767005e05f202dc22100b6077a0afc95302bd00be32f802e82ef)))) (q (q (ReplayFast.packedGroup 6 0x180c62e89db0572009c00f800118ba000c2fe89db0572327464a8011193214c433b85d300162ecc01b8233181210640578aed003606441b581bb00fa1ce40e883bd11820aa45108019018e0de2013c0bf01ea008605f845a80373264298800300a600dc1198419015e008c3b380890b85002e648801f193a3254005801a802301ac008400b800e19dc0008c5d1932000c2fe85310466106405780370c5a302430189db00160ae400b802117ee28c451288b712be0342010cbb30efa32540df880f00420ef40c78325002a01643d9824902fe06041154025800600042fe8c5d111d0086405880f03a2116a00ec0070cee000400186030bfa2ecc3be8c090ffe232c0c6818905da1f4431c884313d20ef419287ad0f4e20f43538ab10bb1006e2e980070002000c3018bb30efa326400d840107f2093c46f895303420aa457481db00960ca41f180850039007e64d8003000210142e540158efa01c43e840119932030c02c400b874a000c0008c9905121df411984190c0631740578bb30cee14c40148953042618fc17380ce800b326402680088003000c002800101d63262004cc99083200dc1638896800b000400180af000a257c3498c9b13c230241198c99083200dc3168a5f074e0a3429888f8800b00041198003015e326420c8037058e002c64c8037000610640008233015e00143c88c5f0012200408c8c9b0f6e12942768aed098a3274058865f003d001600188170e8604e40fe8004801732543ff800b1002004464d8c090c7216842628c9d054e0d9c1b588d30ece2bb4298815311f2197c39180e1075a23dc0b74011800602bc000808d1931002e64c82c707410026000800319320b1c20c8782800b000c057800119320b1c20c83a08003254c00380010f222ecc02040018006001464a8007001200043ca8015001500060048007000a324433b8c9511961ffc0008bb312a619140aa886880173244465825308dd002600380051922325446580010006254c558800904a602ec0624009992219dc5d989a7135604ec64a88cb0ffe22ac05e85d902ba187407880f700120554357819f1892300c5ee82ef02ea2df2002c003015e00040de8953000e324407d860b001631745d9881705c22dc41ee8bd50021000601080010f220092000c2330006326420c8037015e008464d862d181200043ff800717663244465818d00a614c4012877d0f321e541b2812302ca0f440828639023a21844208087000a00fa012c001000e3244465800319363024008cc911936278455880108043326401b85310006106414484d300a602bc4a98001000e2ecc1198c910cee2ac434189ab02760d1c010877d0f3200fa010cc910cee232c5d985d901e205b406b4001800e00043c88bb312a60102000c003192a00040dd88170ece014a000c001000e2ecc00180af0c16254c0204001800602bc003860b046612f41248025000e000c0578c950c162ecc0108953001608cc25e8c910492010c33b8121156201ac341876d0e4204ec0008c5d004d009664d8c090049009e38f8b71193a2bac10640259936324455889e1002100866488c99000602bc30580fb004e000c0578c950016001c00180af0466182c5d9867701f604840108531006e10644558ab5004a1bb40d585ca804b326c60489db0c5a18e401280d106f2257c146863f09a6105c0168324804f2ad40038bb3004e317c4038c0913b61adc15c87eb0b6d009e64d802b0e76009a016c1030715009614b8a230191004633b8bb312a600444344021956a19dc5d9880b101e0ef439c88b70bb2041c09d810d01e21ac40f0811f033d007e3b48c99058e054c076816b17821ccc0374015976632440c68014803b000c64c8419039a0ff400e8aeb024a0c0200dcbb30efa254c46f874f049e1dbc1928ae915d608341c0802d0f62064c2364017900e317c2f487eb0c0d0056648861102ce19dc53b82e88023324433b816914ca18ba004cc910cee232c3ff886303c203c43578155033e309c0bc4003800600243a98c90801b004464e40098012326c1d24009800e000c3c88bb312a60102001c953002e2b740048c5d001a278441a8c950036326400a80990012005c00689e118ba20d464a81bd181214c401b8233175a2b743888025101e07343b287990002245c38e89050b0e162c6488003049d006e62e88df02be17ec00540158012005c00689e118ba20d464a81bd193214c401b8233000e2eb456e877d104217ec09f800b0442324405380ab04920614080828a801b003464c8531006e08cc00b8add0012326c21285a905120c4400d801f1932002400b800d193614c414485a90622006c00a858d1921007e1ab839111be0a5422e866900760f3200dcbad15ba3174410842504fa05da006c01f002e045400d801715ba002462e8c990bf604fc06a8687001a008464c80090bf6006c00580a70156025a006cc950ffe003461580a30116326c09387950306032a00fc01b002e028456e800918ba326431881bf101e1f1c01287db07b21d940db819b051a007a012c5fb0a86324437187f48043005c5d68add18ba254c01a401b800e005c0508add001231744a982330036237c2fd813f029a06f40058229049205c200dc0170386324200ccc9d02221cac0da806702c5005e64880210036002464c8017002a006401080171932) (ReplayFast.packedGroup 4 0x1ffc0038bb30466326420c80af006e18b4604860318ba232c33b8057031a00440298531002a000c003800118ba17f43018bb3031a004433b88cb0ffe08cc64c8419015e00dc3168c09003a0064465884f108e010c27e8799001d00661ed863915d227a41de80c50f9a0c9445581211086056c00c4015804620044f489e707a20ef4062818f064a005410988ab0242056c04c802102fa055400c85d910be21945538cab02ea038c082890902c6084403681b080473264003800118ba000c2fe860317660634008853100a61ffc1198419015e00dc3168c090fda2fdc5768ae9004619dc4658bb30efa0bb445588410f5e1ea441e402380421e64062871d0322008c391400b80163242013c81f107e21043ea87af0f52038a010c0990a62232c01b8233015e22ac021884109fa041438b890908a206a41ef81fd02fa08443da401989fe13f40ba80ef069e1852008c7ff0fde2b4405989e9018a0082005c00b193200dc1198003000210640578531002200643cc871d004e06440118722804f1e5430181d111bd006600f89e10006327464a8c990a62014c0058233000217f400f8c5d057200640c880230a9623e407087168033000c00085fd18ba180c00f80210022327464a85d3193207440c780590106093c15483288023007c00180010bfa)) (q (ReplayFast.packedGroup 3 0x3c004800d0efa000c64c80af0832007c4f08005006e30243ff8025046618b40038bb3004d003e1ea83b1008e011406c4005800a002c64e82330006326420c80af006e000464a801b0376197c64c803708320b1c1808531192a08cc2fb85ed0012003c08185bb034a058a007cc9504e2044438e8209013900166488c95003e000400185fd001608cc0578c9d002e0a9c2e9800f15da1b5c002400f993a174c001800b08760a9c64c803708320b1c18083370a62000400f8c09046602bc31683a501a217dc2f681f9110606fc5128013027a1f2c3828317047e042c1e581470011002e00f8c9d0016324400180010bfa) (q (ReplayFast.packedGroup 2 0x323c00080931921000600180010bfa001456e860318ba001c604809511bd001e0018001000a2b743018c9b11be000c00085fd000a2b743018c5d0e1627c44f9802b0ec9001664e8003000217f462e80af1932106400f8c09046600dc316800b058e278400286890ffe1fb457682a7087619241d2853101a2) (ReplayFast.packedGroup 0 0x1926))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080008009000000080001000000000000020008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080008009000000080001000000000000020008000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080008009000000080001000000000000020008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 156, 175, 204, 207, 219, 235, 243] 0x8080008009000000080001000000000000020008000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
