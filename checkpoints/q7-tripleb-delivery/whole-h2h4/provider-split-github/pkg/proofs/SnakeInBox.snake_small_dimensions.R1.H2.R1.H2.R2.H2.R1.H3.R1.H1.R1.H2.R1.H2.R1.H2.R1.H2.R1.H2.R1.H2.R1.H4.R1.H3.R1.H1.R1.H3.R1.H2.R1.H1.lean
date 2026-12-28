import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee5d53a8)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141852))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x17e27c4b81f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10960b414)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc658523e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12f82e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee35c5b897)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d88a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d82a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10e615428)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1101e9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcdd94242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744a88d) (leaf 0x152874))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x102dfe3fa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11ae2e26e)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb9d6c236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10c611266)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021e43a839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf83ee)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba354668c5)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11762726c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc2d7e23c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfadee25c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f44087d)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x105e04262)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf05d9256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124898)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfedf63ea)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11718d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x115623444)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19626c45883) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x20238440861)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x110619268)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x103145) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e003fe)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x138840)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbcd722e2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcbd9031e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x118e2a26c)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc4581300)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba24c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be33c4f88f)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x107607262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16626c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11a804)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa25449815) (leaf 0x14a864))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b826)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10815f) (leaf 0x109e0c416)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc758723e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfe5f525e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc69873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbfd782ee)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x87)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1121ef)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc2a853)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1348b8)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1181e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc6d8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11be3026e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12c8a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ce12422)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcad8e240)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x130830)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x117e2826c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ea1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x73066)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17a2b44e88d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x106605262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x112a23)) (.fork (leaf 0x1a625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ae0e41a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x120810)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xff5f73ec)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1368bc)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e80c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf95eb25a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c440871)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107145) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb0d5a2b2)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11de34270)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbdd742e6)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e3258)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f899) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14426)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x121892)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11518f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac6d8cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1378be)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21dc39837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11f80e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfcdf225c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12781e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2dc4f897)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x113e2043e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x108e0a264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeedd63aa)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x109e0c264)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12f8ae)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19a2b44680d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c4e89b)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x114e2226a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbf57723a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101ef)) (.fork (leaf 0x15623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x63e))) (.fork (.fork (leaf 0x10a163) (leaf 0x134838)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1111e9)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1035ff260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba56d236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ce12266)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xca58d240)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e23c4580f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1288a0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668c5)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11762744c)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc357f23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x72064)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfb5ef25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023fc4087f)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105e04406)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf0dda256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10ae0e264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x106a0b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc8589310)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xff5f725e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x104169) (leaf 0x13683c)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639471863)) (.fork (leaf 0xf21d439855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc157b2f4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1962ac45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdedb624c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee1cc33863)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x105145) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc758e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbd5732e4)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf4de2258)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239464869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121812)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1025fd260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11018f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678cb)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc39867) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4d82302)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfc5f13e0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba372)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba3544e895)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1328b4)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4561234)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b8a6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10915f) (leaf 0x10a60d264)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc758730c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfedf625e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x10f18d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11562326a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc05792f0)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x4e01c)) (.fork (leaf 0x110197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x114a27)) (.fork (leaf 0x15626c45883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xf61cc2d853)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10fe18268)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63b47586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x103e00260)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728e3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11c63126e)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe618c29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbc5712e0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdb5af24a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10d613266)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be35c678c7)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc3d802fe)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3344e88d)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021f43a83d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106e06262)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16625c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb355f2bc)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb956b236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1338b6)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x120890)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x116e2626c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e88c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2444688b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e440879)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10616d) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf5de4258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10e615266)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcd593242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12223c46889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11a62d26e)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f88e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12789e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c4f897)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11462126a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e54147416582ca24aa234c56f138615b2233c6a90861119647488ed1285099613282aa88c71f1c4f187c088bb09b41554457925e1d544ec875288ab1b5c46d884288a7271c2294421884224c2229c92d0b860a3c38086cd0e5911463cd828e889f24bc16e899505b10b7616e892e889b18dc49b444b8b9e24ca222c237042510f634f85f10879110e15d833508a91106365872c887b12fc44785fe887724ac08583f7070d09563df82550f8910d608583b0886724dc31788e1119510c60c08212885f057c495442d926e23444f288cc88571d743ac82aa885315cc49344278f9a109a210c4210f62109e3e882aa884b15dc4934423931a1922210c9310f5a09943d8441f86120c14143441d852a0e6220dc2e305d20a6a20ccd931b450e361c68c02882f0e346004415871a2ffa209c38d17f910461c68bfa85a30b4458f440f85a22c72206c2d11635102e1688b1888130b4458b4317862e2c42203c317161d0ffe18b8b0c87df0c5c58543ed862e2c221abc35715e50f961ab8af087970d5c57743c986ae2bb21d5c35715d50ea60058ae286e30dc454843a786e22a3a1d2c37115190e8e1b88a8a86270c4c5384329865229821d0c32914bd0cee19d8a52861f0cec528430794860c1c1878a34873f0c1c518439d924a149207ac91f01e9014e491805287371b6c499439986b20d221cbc5a30b4a250a1c8c0c312510e365fb800117f10e2e3b7877312850e1e0ad892a870b20c4419828e870718144da860286ff29a453580878a1e021c498435795ce0ac45744317960a2c1c086c10d12690c5657a896f15ed0c465908b23061b04e449542d196260ad458a42bf95a62b4455389691551002e54a800b06ca0dc456682bf15022a44550800b06e20c4c56682bf159e2ad455b8aa715522a74547837f14fd0afe55f8abd14ee259c53c400b87060e141b88a9306ca2a141ab8a750652299c18b82d1061a0c4418a82bf001636846cf89f68017002c50242bf857e284a18ac31514390c461888a2a861b0c3451d42d185a2292a18bc31714b10e1654a8aa487070dc41b2831315722aec5538aa9152a2a845488a8306ff29c4534896114d50c1e1838a1f055a2882183c30714450dc654382b315110d96189835714e50c4e1b2837106260c3c1838a45148e28fc5198a35145e288c0cc8a2086e30cec52a43658652298a1abc35706760c5c52b43578652299219dca4d0006293a194ca5b055e297218bc2d106262922168c30d05a228e2186c311061a28a2188c3150622286a18ac315062e367c6ce89f4862f002c5014315857e2842189c2d1061e28da168c30d05a2289a186c311061a2862188c311062636746cd89f28627002c5004311857e283a187c2d1060e2892168c30d05a2285a186c30d061e366c6cc89f0861f002c4ff430d857e2832183c2d1142a0c1c1868d971b2a27b2186c00b13f50c1e15f8a0885a30b441838d991b2e27ba183c00b13f90b4650582bf9246281a005c91f13f1002600489b300150af600489b100150aee00489af00150ae600489ad00150ade00489a90015001e0048991001500160028953000d0ad60028951000d0ace002894f000d000e002894d000d0006000894b00050ac6000894900050abe000894700050ab6000894500050aae4928921127d0a6e491891f12790a3e490892512750a1e48f892312710a16005891d00110a0e48c800a8503245c005427f91f2002a13ec8f7001509ee458800a84f322bc0054277915a002a13ac8ab001509b637e800684d71bec00342698df2001a133c6f7000d099637a800684c71bcc00342578de2001a12ac6ef000d094e376800684a31bac003424f8d8a000a126c5e7000d09262f18006848f178400342458b72000a121c5b7000509062d98002847314cc003422b8a5e001a0ffc52d000d0786295800683a713e400141d189ee000a0e0c4f3000506fe2778006837b13ac00341bb89ce001a0dac4e1000d06ce26f8006836312ac00141a58952000a0d1c4a7000506862528002833f1284001419d893e000a0ccc49b0005064e00384990009064600384970009063600384950009061e003849100090556003848f00090546001848d00010526001848b0001051e00184890001050e0018487000105060018483000104b623d8008823b11d4004411b88a6002208cc44f0011045e1c68008822b0e2c0044113850e0012088c2850009043e141800481f70a0400240f784fe0012075c27d000903a613d800481cf09e400240e584ee0012071c2750009033e12b8000817b095400040b984a6000205bc24f000102ce12680008163091400440ad823a0012054c11b0009029608c80048147045c00240a1822a001204fc1130009027608880048137043c002409981d6000204bc0e90001025605280048127028c002408581420012038c09f000901b604d800480d702640024067812e0012032c0950009018e049800480c301b4000405f80ca001202ec0630009016e030800480b3017c002405780ba0012024c05b000900be02c8004804f015c0024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x2bc493456f8ade249a2b6c56d124d196e2b889268a770acc29d46578f5e24c21cec09107390966000825889e3000c27846558e6624b2329c2b101d90c7618e893086430c844984323864624c2193c32712610e3e15b838e864b0c9449845e9856a17a2328c2af00dd02ae055892685870b0c4964029855a00a20b0c16112550b06160892c8513001414445bb876624d21ddc3bb12690ee61dc8934876f0edc49a415d82ba24aa034c00300d1092e15885ba800f001c12542d785ae24ba165c2cb12590b26164892c858b0b14496464f908e24ca326c84912651926395892c8c8f212c49946358e5a24b2319c2bd122918b6398892c85bf0b7c49742d585aa24ba314c8cd126d189e46889368c43232449b461d908224ca30dc8d3126d185646789368b1f232c49b40c1818224a22c5c58b125113ee15784fa8b1b163c49445858b0a24a22c4c58d1251161e2c389288987162449443cb801212021dec3bd078225021d2c933112e14d427b40398072130c496433b87960e9456d8add15a62b4415f8615074a2b6c15f8ad115a62b742cd8abf15862ab454a833a8c2b249c0688abd15862ab454a833a874b0e9430a861b074a2a5419d8aaf152e0e8c2c8837f07420c3c2da839f145a255c517461b874a2aa45568a95067518565538aad152a0cea308ccbb09ba32f22fdc92b026617e608283868bcf249c25f849488ab115449940c5818a24a22f2c05f053516d62da8a408b5716ac6b345e38b5635921d2c3a515910dfe1bf8a6c8b23164453d45e18e5e24b22efc6d70f69177663582eb18d9056e157830902b517665d1866b1749175e65d87d31979175620f835d069d172e002829a8b8f2f7411a8bda8b8b2ebc5d88ba3174a2e5c4c78b8e8b7f31ac3af8c6c858f0b1c49644d5925a0b2c4aa82c6809f013c26a89288b7322242b9416382c624aa2dbc92f051a0de429c44ad8f9e1f2c4a143b583c607721d4c711096e1cb21b2c5ed0be60a3a1abc21f04150c5e2908584862b0cc43e9893085b70b6c49743138bea17dc14742fb876a24d2067c2ad0959026604c80cf050d0b4663582fb18d9002e18a85b705a20c5c1948b0306ae002c54a8313153a0ea415f8ab080170ea415f8365156a2b2c0058ae48b6f0c445964315967e2cf42db8315165d16de1948aff080e103c1f2c31116550ca61f285b7074a2b2c1948365156d16de57083a5158e2af455f8adf15a625ac56843a586522acc54a833b860e2a62194c30706262a7a183c3a50b6e16e4194833b0b6a0c1a2dcc37f14dd16de2c88a7c8b6b16dc2da8929147a135451f45b7925e24ac51f8051147916d651e804f147d16ce5f4800717d516c66118005184916be61885af18620a6461945af925a16bc61882a5186516be497870918650df62d7892919ce0df467445af99ce207467445ad926634dc44d8d388b5724cc6b185351ac10e9e6c182bd1b090dc66c580091b190d961898aa306e216441b28a8086270e9c2d5837f062516ae2c88a7e86ff29a41bf8927010629aa2d2c5a5182e305413989348b4b24bc60a86e9182d168e49b847508a223222c8ca77012229e20afcad115a616ac2d482aa82b701ec037409d9256056c04e815e8aff0aac159829a8af324b43fb892d097e1c2c3964577926e237431288d08aeb23f444688768ae721f44ed88768a0f141c324456b8a7e12cc25645698a7a14fc14745618e0a221c43d430186021d7c49643bf9a3a0efc68f455f837e0aaa2aec933108e2754424455b86060bf414d4559820613d22abc9371192278446845518a6a24ca29cc92f08360a6c021844e8a6f209c414828e8a6b237c49b4533925216240f085318b2a0aaa297c379069514b60c18185050d14ae235834a8a530f741ef89408a4b15d4493452392c6072a28ac1e501e60732288c43703d20722287c18500dd142e38a8719051d013e027892a8a0b24bc16d82df12b6207449445038eda1ddc15541e1925216240f0858489f31eb449844f7908624ca254c7c909521efa27ac1e503b913ce0ea81db013e13be0f3829a89db020405544eb910e1c3443b44e98b5a16bc4a144e78a0215ba272c6150c22250a271c6130c32250a228c79d08a1138621d893489bf150c3f744dd8fb61f5c15544db8e1a20c443b44d992e2058226bc70d0e59134e215872e85b30b6449744a796b62dc2012cba303d62e92011c02300b2009425344cd9372163a253c4a7126913263e489bf0f85031e0638928898f1ed449844c58f9227043e344af9a960ae46a644ab930e082a254c1ff08b9129e495810b045e0592064c0c91251030e4948965018512961a589a3068d024604885231251128e6478ca2894333c415b8cf2893b35b424e449f8f1e1e641a342bb857635da24ec2bb1ae9126e387872c893324b4133826b0e55125e106898304111256493869f0a8215c2128c92d04a2094c39544938d3e17c424744918db224ca247c601048e17fa132c23904c912362f8890d10f9099613282aa891714f427d4489849a09242fe448790121fdc1a44265925a0994134872a84cb08e4132448590f627ac43c4483925a1cb44ec872a857735c415d8d7288ff1e5c1c2447788ee24a223ec63f0c7a0a3a238c79708e111ee482891a88ef16144e1858688eb18ec31c828e88d311a44934473924e1a7c2a0856e88e3)) (q (ReplayFast.packedGroup 6 0x15e0578057015505c65aa817116ad1f5e3c980e085f724d417d899507711f4e3e885170f891f266838d128f6b2dec5c1424b86ca092a339cba30ce62e923d9c0dd0535002644f80088f63223c43b47af9266209436b88870e8d1b2e36586688f5b100c495429d85460a741434195832a065c14347ab8312062c14347a19926326a3cfcc050922301a3c9c44912690dbe66e836f19bd07fe3e481ff0f7d1e4608589348b7b1b5c426424b8b7a092a070c61513d618a206dcad315a2036c070829a8f0f1e1c49445618a6e15823c3c23701811e0e6598cc68eff30141308c068eef04dc104470b80961c2a3b9c35d069118b6369862c8edf17fc0dd86048edb0d9443b476b9a1234546914769862a0a6a3b1cd410806350a333c66705551d861a6899d06911d7e5c18b968eb309b43e340bb81760e1a3abc001051d1d5621382ab0dca1f223a9c6d30ed618b23a6c4ff09f51d1e27b82490c8d12f61048979041d06fe25e85e1037e180239fc92d097e225c31a439b8a3a13ea130c39b04c224c239cc89d110621fa0edc1d912e2076a39ac4b5019d1cce11782148bd717bc2f5828e896f12dc06744ed805613b2398c835126d1cbe11a80910b091cb608386528e57249c28485930851099e326826709ed1ca636686688d371a6c393c5f10d311c6e10d818104291c4e143852d01d9021e043892689b324ac26c842e8a6b14d42c744ed924e0884276470b8056048c01446ff82d205b414d46fd8be2223c2b945358a6a24ca37dc5f10b711be649b88db104a163a1b7c36f100224c2154c2a705520a1a37bc82d105e0a3a37ac82d0de71b9c33445918b2232c2378cc9719611bbe64b8caa8d0f31c4643467f8742316a33dcc4518b516ce6228c608b5f16cc2d7467997522eea338cba9178119b62048b928bb72dfc5c945cf96fe2e621f6c3ed16e10c0e1818b4c8b8f2ccc5a645b586062d1a2d8cb33168d16b62d2867f198116962c8867b195916462c88679193116462088671191110461f785c718e50fbe1d085b118b90e862c883a107de104460645918b4a311a1d0c591074219b45e945918afe173c5de457f8ad616d45d5456b881216b45ca4409881216445c0440987da15ac5b943ed862210245ae431186060fb45a4430387560c4459a42fd86061d943b382fd0afd122e3cb84ff055e18c428e848a8b57229c2ed452791ea218a287c9131145106648988608713244c293405587120152183c3070d0d0dfe1838ac306fe143c56c43ab860e0eac20c8ac4895f12bc2d546818d0216aa376cd1b1a511bae68c8d288dc3346c69346db9a32349a36ccd031a1d1b266818d0c8d8f336420a46c5996e3332361ccb919951b0665b8cca8d7f323c65246bd98ce31f235ccc6918f91ade6348c7e8d671034628438d978e0e32355cbc907191a5e5d08bb28d272e7c5d9469197422ed2346cb791715002e0058b688d13002c5b3468795860eaa183c687060e2a6a343ca97155d0dc66bd8370881f35e41b844079af635fa1f2cd791afd0ca61948b50873f0ca45a7400b8652002c5a9433b873e2cda194c68707ca103c203833b06522c02343c39f16751a0e1cf8b3886e335f41b842bb9ade0aea2d5cd5d0b55178e6ac85e2895f34d425746819a6612ba20bcd31082d12866978416882b339420a441399c6104a1becce109420df467544a1894233d233fcca90cf7325433ccc850ce331bc2e3cc590b631694621440d98261032205cc1108150ffe60783fe8b5f302c1f745a5882216bc2d88c090b4a30622d8c5b1184d16be2d78c34871b2f641c643c997ae0f221d1cbd5074516ce5e883a0882319b420885b3179e171c5ef45b38b662fb2336cbb90b9f2e9c2dacb910b5b2df42c8cb6f0ad72d64204cb4507db0c4459843ab95ae0dfa188c50f062210241f68af915aa0eaa188c3111649143e5608419952e2aaa187ca2f061d0e9e516830e86e310641b883a71b110dc61b88d908833106428783a71b0d143e1b88d8e895f12bc6a485ad1a7d12be2578d52882f105c6a385ad1a79105e2578d50882b10541be8cee882b128467c441388260df46764413894233da206c40d0826169461044138b6230ba206c5af1879102e205840d0b4a307a206c5b11859102e2d78c3a87ff0ffc20585a51839102e2d88c2a87ff16bc61c43ef87de0ffc2d28c1a87ff16c461443ef8b5e30da1c6c38d07de171c5f343ef8b662fd21e4c4170792171c5f243c98b662fca1d1c4150746171c5f143a38b662fc21d0c4130742171c5f043a18b662fba1cfc39f081a0cec57e83fe873f0c44594437f86fe102c1f783c915f50dfe1888b26861f0e8c2c8837f07420c3c1cf85b48983130401c892686c7337c1b18cdc870320744948381103224ba158c3650a160a3c268856a820b0abc047850e81db0ac4099810501d90af615e88fd122901be157807700dd148e157808f00dd145644485cf0c0903ce0f280f30a46145227ac2ad0ad511ee07f84f48013002423d44e7924e1514273466b855e122a21ac93511e210d2233c69f08cd15c611a86b88903086c21843f987f200241bb845f090111e64938571137610921efc20b12f6083a063c35f057a0f7c22c84788187030c06340a78566029a1d8c3b112690c7e18f89308cd300043644663857222d2330c8451265197e15e8478815f) (q (ReplayFast.packedGroup 6 0xe4c12c497199aa104a4b7c4490c3510ce49b8833086525ae025802892d30fa432f4967843a085c4a04965926e277438f83850c41257e4af893692c3209446d861a92bf1df447086251031255e3be88ef0f89255613182aa92a71df449b4951896601424a7c0e1126d253610d81c88e7f1b5c39f436386c61b224a5cc411891248e17a82f91281032649185d71261013e027892a818b24a4062895b0191252603180670391251e66189458a8a33441be493f803e005c277808d03b5214e4298d1e927b2d542718b5692772d540bf8b5680e301c404a81c880db01b404281c88f53007c00b823109e51e9e3d387a909ed24e612682aa924732ec19b8cbc81a7007c00e8ad315a2036c0698927113624a241ac0c30c9d1bb66828d071a2e1bb41d382bb106a12742f1886f90de1282472c8e50c650be663582f918d90bfe29b86cf0cd10bd66368c6b05ea0bfc48fc92f0b7e24b2180cc6b134231b217cc30105f224ba481c92b026e240a409c8130fea1fba384c8bb100916a61ac893081a303442d48926854b049c095828685330a9414c892f0e1224b248ec4bf0d5217fa087c10f0535246e5cb8bac90d712fc435481d924e2aa440e476b8942117c3b544ef83ca13ba48cc3b101d20ee2276c92706ba13b449349179266172427b491584ba0a2c12c491384ba0b32339c4b3019d0dfe1bf867305550f0e1e189408ceb2e8c33a8ba484e709cc49a4909925a0b1c4c982c4920f117c684490387f60e1a47dc993064523e6410893502120bea47bc509055523d649a83f7076123c649a83f707710f161e289348e5b02443df449182661cb2130c44b0c39030e13084911259021e47889328087010c06140838106021a479c82100060a6a469c8d3125523c633089c70c8d23ae0ee896503b1238e026892891bf03c411081c491ab223c44048d38082234611d8386919f01fc19148cd8722019406048cb98aa24bc63a8c770b7e310433d42c3925a00dc1f382c291930d7418587608dd324dc3c9878f0c2914c62c985308ca724a426189bd0b11028e0e280a3039103f6496825f059503be07780fd0ca501462e688890bfd013e028804f125d09ce3748273125d207615f83ab103a2af2463c41f0ee512de2a985ef09a212da462c92d0582266c16448c1856a0aaa394c6f70e511dfe3fe880712851b1e130892c8d6712444228668898f24c4263865686c70d8c363437d86c60df2341c7630d0516be1b785ae87431d8c1b7830f074231821ffc36f07fd102e1b7840a8d1b0dbc359439f8ec60e7a19dc76306750c0e187876306050ca63b1832887df1d8c1b7830f07dd19fe187876306de19fa336c763061e19b22b5c763061e15aa2d2c30f06de1d8c2d24411861e1d8c1b78411190d16d618787630b6915fe18787630afe2eea1f6c763061e0fb2188c763061e0c421d5c763061e0eaa15fc763061e0afa204c763061e10245cc468180161a322c8c76306de0c3c2c843a7874e1a02257c3a7095d105e1d3841689430e9c25046d98efe1b62364c77f0d91104e1b18412882b0d8c66d84148a8b1dfc67f445f8efe34021f9c5450a920a3a1bdc8070c6508fe22383f306f608fc22f83ca917b042432948bb826204d414348b5924e0d8402b4885926a042c0ee413d827a04fc1434883804a2eba33bc883110a250a33ac6770cea0aaa1ecc3d91a551e263c4878b051d22ce07b829a8c0f181c4e38600916305744be816485fb31ac17e8c6c915f24b41748033059122b6237890d07bd0a5e1498297050d22ae49b863711de1882454c5190f85229e10d83de9147049c1ab489b95a6166c568441d88d6107244cc44b0b9a0732445c2ab0dc612a2415c6f710560a3a108c137045e0842437cd251a22344a435c6a50bfd219e68e88211a3d2196118820e90c70c3c3b18b4307d90b9e412890b0c350b9617282e71281218640787ee90bb106c265c26f05bd12c626584b1019d215603e81e703992136495822f0216058a0cdc62b033608bc109484b8bba317c424cc3f1891184e3098b54908f31d463b85dd187e19ea422c7010e0e0a3a421c88f0ed92106382887a907f0f1c49a4839910e21fa415c93311b61a2636784f680171d8c344883916821e7c415800a90730e7c005479f82e22cba3bfccfb0e6233f23b1caf508962bda1d3c9350ec624aa187c30f09820e9a1b7c77f0f3e24b21b1ccdf19ba20dc1b1836f125920de1b68926906b36041b8482b86760ca2411c42b0a06113a01fc03f004600a2410c85d10b60aaa40fc137027221da201c40307ee21fa40ecad301a22b422e0c28f06ca17043b7481b805600a23a9c75312591d662c581b50b09095e12b8758903324dc47780e08cd7165c2cc8942898f26ec26343db87ee0f6a28dc51b0cd5202e439886f0c41202609b8805846e125a400c88b0579098e2f082630c6909a6495804b125610040858135070d0966138825884a709a412987c286db2004404836d1259200640289308b3f24a429084768b3b167c2ce89428c5b24b4215862d05550bc6178829a8eef08bc3bb400991da00223f9c09103a91fa647785210f7d1f9e14b8293032919be5aa817d16ad0dfe5d1866f17490c1e5a185b0857f0c1c15f837e82ef00e425f80aa800f05dc06e80068fc731d43f0cc4918bd1f7e5aa860f16ad1f7668e885d1a3d) (ReplayFast.packedGroup 6 0x11e2454c7d1115128261ba835506951f8e62b892f125a31042ee87e2937f0db43fa834a8de71b3c37949af8ffe1b5c31a48bd8e560aaa108c1810421211e62b892f1896317c42344cd8ef2133228dc5010a3521b63e68420902703c445e47658f26186a0fccba303f22e922c6c9bf0b191cd64c588110fdd1bb615982aa8cff21b4438858e80531c5c4094023804600a22b6c67f0d0d06d60da856c8c47134439a45e38c46146a24ec765055510a62f1849c861f10a45048a95061d17162e286ec90c7282454a88628d0f10a434343a194122a544d783a08d7f10a435f44a38852128a181ca95060519fe54a8a090cfd19b654a8a090cd915ae54a8a090ad516962148a09152a26bc2d245b5952a16d22bfca95141215fa1f6ca9514120fb215fca95057d129e50484a68813282454a84088d032824340400b9412002c5bc8b8c8b2310a45048a95135e164215dc5c5057512762e2849c943710a46454a1994122dda50bca0916e928562148c8c899b1c5c50a403d899a162a014c03d0051199e1bc83468ccb19943334a158fea24442a68860882324442a6869887df28242148a9507de1a1c3c084109427272415988208e5f040c0f285590e5e0762122c241048a13da4e5ca0f1395284644485f110ed283e46d8081126128364e485ba8ce319c41d14a0b910e209443b49b7822602b414d469b8d62187c34d410f8126017c087478198aa0c0462b45c5926a35a42248d6a885332042148c810f02320a214c9310616320a212cb9d0b8907f621489b7084907e60fe81f9053528265b5818f16d9220e5c78b9b110520761b083488d8f017414d45ad9a26330c2d643ab952a1b1c503881d154e0eaa503c36113f900d601a82e912111dae663876a940b241c68a499f81e6267a501c6790b5d267e277829b00fe07320f7cba303de2e9225ec23109790d361a7899f069909b613684c8940311ac3bb49ff86f20d2a4fec379069d16a63cc878f0efa16a41a74311952a24a455e889b0621077e27781de93f72a541d5881c92732e145cb893893f31514631476b92e21daa4fbc70d0e220a3a4fac933110e191a0fac41b03ea0b921d5c3ab057e226c55f49f3826e1cca3dec0830102195a3dcc4270f721ef43ac49dd90fa277443d49f1846a1a1424b49ef88fa277a4d0c3551341156e635855b18d927361d18bad177d0f0e63583c318d91d8e054829a8b5b25146834431843210c21bec9cd0c410dbe0c08212861f26bc1be876306de0c3c2d68cd2874726bc1d145af935e16ba1e4c9af07911aae4d786aa871b26bc1c643ef935e0fba33fc9af0cfd10464d78410939b273430d49ed91ae19aa409c543102527962a8861a93c30dac49847ed8fda0d224efc22f0411276610c87328adf249c3ff84bf0add275649b88e10efa18a23c3c929009a1e1a4e8c937121e1e3c31049cf8a821a7434c47b5975e17142ec87b49397154446e81c493930f1441f829a938f2d5430b8b568ecf31ac3b38c6c927300945d648f3907e23ca178c76f12721812168cc6b18da0b4417847558fa61d52210c4211261268e00282aa91e70f1447948f78a3a1612210c8f708411f3649887cd13451ea604687a891eb24d408588f4938707a40f18940818b023406249c183ca040c475495b925e0b7c4ad82da937b18bc318828e8a0731ac2818c6c937724bc200804d05a926e6200892e936b24dc3cc86209367222449949b1925608bc09b843a8a4b249c29289b50e5526be5e6822717950ca61948b4316951eb63d6893487d7152439a403b925a00ec0cf82c707d60f8c43b45a78aa2236c19145a18b42169c15541d383a6090c14748bd83060e5445e4949810208840e289810385198629a88251265039e07180e70649154e08980fb0649153e499866113a61932053c54f0aa60a3a036c06d00e2252405349ad90fe272443a49ab88d604dc10a44ab805e01740ae420d895608324d4c379053a1292399c1810e651c9e48686b10a821c9a4d3c5410d31269610d820a9327033c39a899293471b5426344f5828613d24d0c35f1281266e10d820a8a4b1494493495584562552292c5090b2614924b1c929102e167a0e5c1cb12c6073227ac36509e92656498832512c60c9a4c9c03b1259263e38e871f08e91db646d86d88d2f22243b646918d2e1a445d18ba51736263c5c749919266237427b47758e3e21da115c65b045615ba36cc9370b1e273c30d46c98a9e154c1c246c7957a2a5415f445f98d631b42ee87751259105620a845e87ff105436443a387460ffa1cfc39f16c50ca61948b6488bf117c36c46b388be342a206c37d197e334a205c40b06de103462946a98816313a2a2c40b18990df61be85448827335c2094227844e1aa449342ff82920bfa334c1511062142c35986c70cd11ca60a4872892e7086c3d5820e905720ac49948c188d6086c09b8732910b23bc3c9888485cf0b9c49b48b18a821ab42cb84c28deb1e5437a43a9875224b214fc29f12e50f0e3b2855b0ece23021dfcd1d1a3e0efc1e14491872a124240ac8b11255002640a8008876724d40728111076524860c7830d0d16082236ec0c312421b72309c61316ad171e34185c681c3038449b498d8c6218bc4c5c71f0e3a0a3a4c4c93311b6099a4c2c8ef0c29260e1c9897d872a0a1a32ac4bb0ca925e646d893692e7)))) (q (q (ReplayFast.packedGroup 6 0x1341fd837901820e4446686c702cd01760fd8287009610ea011ca75126e1df41fd893311b624d4085802314ea24cc49a810b126e236c2f189270d3e139c3be80c307f615043b5822f047a230c39888ab0b1e1d940c7822d08f607740f381e9083618742778045026e26ac0b38889043a05ec02e8a791282268418c838e804724a411d84e10e6202e4455861b0b1e1d940c7861d110a0754277808f104607ec01144e187f624cc494823b009a24dc3be837912c210d405980c109c128fe0ba829a871f0dcc1c7461d81f61872461c937124e08bc2a0869f0ed624cc49a810b11b61df437c818f0c6e2a243c988c3110a0bec0ea808703d6024441087d10b2628fa544c9370efa25844994a75921a24da0d3c4ef034e22d24bec04505b1208e05c897c8cff24cc31ac889104a13da06cc0d901be0a6a30ec0e30b75182649684bf0ffe1df449988db112e1edc32488230c1224ca0b9c1731281001e003829a8c13172430e824d0c11139e06185e3124e24dc3be892d0ffe24cc46d84bf111e18d434f84e70cfe18f453a4a878ffe1df4499845511b617243db82aa84d724b425f87ff1266236c44b8087122e1924135853092c3258449b43f9878e1b4211ec447047a0fe2542c0a503852a0e14d841b008a0b8253bc23b087507ee09d8a7683ef07ec0fb829a95030c1c53fc79f10f129f625c8479037a181a429c8531a3929ee2e4853086970ddc1a540eb81c603ac16d406d80fa01b22c2c04f009a161248dcb8312360e8a183c5c7060e067218bc5c309ed032e3588316818b24a406580c4818324a409d813301820a1a53cc4c7122e109a53bc133050d29d649684bf111e27dc31a4a73921a24da1e4cbad079128662a28a1888af013c22b4a71924e12ec2ca865a94df166c05a4a6d80e20a6a535cc790d7d20e638288388bb3280c2ec81f494d316fc6204921846e248239bc6d70e6d299e4978c550b7e28b2368c2d10566140a210c6d1084127be4978c570bba292a4d2c41f13dd1b4636884c686e31eac4d242bb85760dc24ebc7c513ae1f0a209ccc308250dbe117836e94cb1aa46314a57998a104a409ca570a0513a656984e915a11ede28487d10f6d04a60948812881f015407c43e587ca103a27cc50109f129264eb88a88de7209c3794a25857e16c250ccc63142f31e44584a15994e1bba4f7c35906910ed650185b2845308a41da49cf8c3e273a3b3ca4314361d9c33d86751405239661f88e493ab008c14349b796f62e0c2e78a48935332d466348e58b66290c50d85bf18ae19ea0facb7b0ad6009450141f383ea07cc17248e3803e02342794727831a055421045ad8b5a3482383cd1d11e6347a2e2c6b30b891aae34f87268c471c1c29f862288171aac205438d871a102a346c6ab0d19101e1c6868c85770aec20343e585760f9235fca150d7d230650a8ca09163285464f439f873e2862194c32914310f265e283c8833b2d8450b403b833a00ea3f6c9d5126d1dee0c789ee8ed7289449346f38ef61bca01ac03512591ca6407892f0702204447182d88cf311bc3f644f5828213d217fc14305fd19a60a486688c83050c39445e3830223022d7c7310a6916860c7864089ff13fc2f144b78e0e12da0e9c8b1125103d622580f4812b02544db41a38346074a291c6790b5d0336659876a808724a4066804280ef01dc29140db95a62b442d080da8d0f112c52e415b82b626a2082c67b0d0e3272060c08f0181022603d810480e70224039480390062392091c12113b1047e091811f050d15fe2bf85ae94c7075403381dc92732eb4338411d823a24e20adc08f02b529866538cae94bf233420d4a5d9266221c36b84f686df08641b7454b8a8e152c1474a5b86ba107c3b0453b8a2e14ea2c6c181097914ce49485310b1a14ca52ac4a70b9d14be146852e8cf319b4012867893ab26f44ea44df92161c3c40884de8e6b1fd42a18734943731dc50d411d94aa2eb208cc11d0232250251cc359069d1f8e3f18a3881ab2b4c06a8ad094b31c3c4858839904a20e252bc2b505a107f633581fc94ab17645c74a4f949e16ba2d0c0050b410a9622584f684170a941054a5384760302528c6b31a29293e3b88678949b3104496892f18ae1774516449d98d631b43b3849c9197133c329430194360c044654a4b98be290a524c025175926e648687ad104a20e438289b8886308bc218422d845a0ed2523cbc30791291668e89c91a3d26e64dc892a8e5f270439749e7862614dc43e487996be285a43ac87913ce21d207ec2e301f91db649b88250ed9290e63a8a1a930324dc47086310b1d075e4c081d692db071c4b681c89483129c5c24a3f8a1214ea3b8c4a70bb5117e6358c6d08be1dc44a14a3d845e084a51dcc751473286c64d4847908e286a1f4c6d713e90dfe1f4894083f307e4002837e946f32bc4a343a3977e0e8a039c0730ca128d6553892712522af444d866c92b325644964053809e014a519c7e3143525661658959059128c668e8a131a3d1ece053828f09a2033a06bc0d70f6523562f888d4839f073c0b248e792661b5c44388e709ed28be2ee8c3e945b19ec34341f1974607c45d24a2b811a0a6a514c2310411289e2e1898a944b12e42ca84789447288414748d58e0a2352393c6370e4d288615682b0943f12fc447848e8eab205c3aa4a1d8a62) (q (ReplayFast.packedGroup 6 0x11ca2e8ca1d126115562aa89368af70ad4308449f91b227b224ac7ad10f9124e3c986e913d21882243ca8d126d0b7e0b189a10ec50b7649782dd12ba0b7a239c6a70c65114e4988081063e0c8c05180f700d90f66113869f041d0f5e49a83bb12ea0eda057cd2b015e24ac235812284cb24cc41287c484a3223c25f8492815f28fc496888f07ae34ac057878f05421df4498879908d617443b98929124e12fc249892d124e12fc34f8541111e1e5c3ca8313121a278c3cc849f090e0e0424a847314e2099432d85310c7a094434c857b0f810846113821087af24ac1178d2b026e11ac24b40af925602bc1178d2b026e11ac24b434d8eba13c205dc6170c0102be3be8795147e1e5c057892f017634ac495812504321da205dc93106ba249c1b38313125a1c1421e888f0d3e12fc1318a1f037e0aac115854908a624ca057cd2b125624bc51f892d150224d41fb8a6712660f6411780af125212dc23885e30b8610f449340af947e24b43be89310f1e1e6469580af150e013c1eb8386815f34ac4938081069a27f405d80ae87b324ac1178d2b125628fc496893507ee299c3c7879915162a1c027838707af0f5c1ec83489517086c4934a878f2e1e5421e89b70b8611c2540c219125634ac092876894cf042c49a476988d61cca0baccbd01921da206dcaa9124e2af449484a710c62d545ab87df02ea036a529c9290a620aac28b85888ee711ac3b94a3f8f1e34ac3be89310f32107250ec25d063d196e493828f13ee15a425a82630a62196a217c045085d174623585d08cbf24a41bc804d1199116622c865e93fb34ac1eb83d90ee5174615086668497174412548cf85361bfc0be8382866724c421b8333119d26de388831307d5188e1f58623009e240c49744d989b2058c0228a1c9343058c024838692ef25dc0ae499786ba27f24adc95b126d14de4978401009a14dc4dd4991904a28424b5c90f0f1e256e18c89e9115518a646e8628922f173446e864c8b8b35542e2445d922e1174323493f883607cc478c07f12d91ec62f887b08f8b154431340f3830208640794505925e0e04282895d05b90926126824907051f0e3e288f10f8523ee3ea87d9128523162eb8c92874704741d148c384762212166c25f059913ce04d80a110290c86190831f01ee0a6c00b806b09e5224649789c110cb0a6c20d826f12b50bb617689c2909f17344c841ed85a207b44914837925604941fd85288bf724ac1fd804d0bf514de4cb82d6893724b4443849a862f24cc38f898b0a6e0c5a400c8bb12d50c8649888fb06411ed6341892b16862d2c54047b39706220c5ce87b482eb05d4495434785321c3c252406180c20d1a3c3c50b0f650fa61f4893288130a6414682ff941624b208ec9fb0d062d2c43c8b850812047417f4745911221da37bc92906f21e1a36ac7ff0f6d19563ae86548aff2e3c2bf408f9252023c5294513987e299a27dc51309f50d9e1b388368cdf24dc228890b0b1d16de5aa8b57125619bc51f4587850e14b408481dc8aab18dc31044df8fee1e3c26f43919252013411b8379072114a60b6804509b111e60ca89de879b1a8446c88008727116c230894086ab086c0c0886485ff27ec3418b4b10f216c425389b716f615ac0128670858f005c00c801b0b6d0ae64fb82ff051d008e1508022845b24dc46d822c84d712fc300422d8dee163a072c2d901ca0b520fdc2730e8a0b52060c5550d35008e499826b004603020b3c9370b1e186c0c78884818324a41bc804d126e236c42783fb0efa0c6449a810b0476059c39883930b1e1d940c7893f08f6030420d826f05c1059e49b88db0efa213c4128929063208ec49a810b126e0fec2c7861b0eca063c21a891908f609c40604023845e178c499893711b6213c461873115221b642c7818f0c361e4c49a810b045a08f447688e91516150434f880304d6008c1fd888508f6079c0f4841b058e11e40b3869f0a821dac49984790b2619ac4108891010e157436a85c90b0d059e33585bb0572224413789a102ce1dac49988db124e12fc36b8479010e07ec543416789de0b2c4628045079a01640b342c7898212fc16388c506aa14a2063c439018d2a463be8936934f1ac431b84e0918717c449b83fb109e2a2c2f18a9115262a5447688e9126624d413785410302042c34f88030df2230c117863d0c7e1b3c36a8885051e079c27784b3008a11e42c389a70cd622442474a9592c224ca549c933109e2a4449b83fb086a2582548c77d126d2a3e04781d4951b11f42c7458581221612545c5e3124d2a2621f81dc94f309c421a4a7589461b02401c895100507ce17182e903e5182613782e305c109ae49685e3124e1a7c49986d70c1224cc2f189270d3e150449b882504d51826494804d126e0de449a8609061a29da50ec0ff0535271613785ba85e713bc17989c2934f049437f8166930b1f7c4e382aa83e707dc0f948f184e614120dfc1bf125917ee11d85fa909f243449b426b926624b436b826a8e7f24b43ff873f125920be49385410d3e123c2c3482384de0a6a363c2f10c99161e493869f1439008e150802284d7249c496826b097e11e2036c4ef00da0a6a273c589138a161a241c7ff097e120a270c69f134d0e3e49988970b8620bc22a4319926e18dc4c241fb909e19aa0bdc935021623c2060c9290476) (ReplayFast.packedGroup 6 0x1de10f833b0652002c4978aa5176e101c55786930d220c1c5c382bf16f62af4556892f051a24ac0988aab02620afc55e8355068601dc1438a7b1269087e10f892a8d272e3c00580250d252abe0058b890d21087e55786830652002c55b8937165e048410f8ab1033624344db8932956f2dec5c386910d1a1ed43d94ab588e222aa559c90d11de26d2558cb2f125604841b74aaf925e0afc55e8b2f12ee24d2556c23109012aae1d5841f12be24c2552c00d05221e6c495457f873e2dec0058b870d210b061d9861d0581144e2b5857e836b144c496408986120222047c92906f2023a0d9c1b3036917663d8892c8aff17642bf408f9252013404748df85321c144cb892e888f020446f4197804624c203ac07501160c240cb86508797111c1e540c5925208c40624977925610040858aa3047601344bb4a1b8a4220443df422b924e12fc11543c59a3a347c42d83c50dd927860b8892a860327bc1808a42848f091c126855c87331e6449b40118022003420f83988cf7290c50d87810cf507e63e289c703f117464f085d0954724ac02684010ca91cb639686f6954324dc3cb895a8a3718ec28d4a9f925608dc24b48159266170c04386cd051d116602c802710290d6e21c822306b61162236c46b13350f0e0408510864b23bc23a862082330f9423682ba81a32b4c56880d301a20f0a08bc31f064a045c08c4a9d85321f941a749039256013448148758f5a0fdc43a4a9b91120e0a54cc977070d2a5e62b892f0d6e1af4517854485df0bbc1764a2182422012419c831070a20cc5104a8f889223bc54749ff86c20a344ff4a9582421112549c8250ae52a1e235880894f724bc1bc8a8688ff1ecc52340e18aa225fc23f80e089af221c36684d694e31124310480d8b3220342c441eb830207ac0ee420b8432082a4e9c8bb13bd06c60cf81b10c050d9e1b3876081ff03fc49548fb924e164c53d85e691a3249c49987ff0dae1cac5388747055515ee2bd81748d7323ec65d40bf821608ec0c087a91382075405f86868d6f1adc35c878118c51d764fd85b08cab24ac08588d0897719543ae84bb13a52a465a58878951b0afc4fd8abf0a862aa2525c71f09e927963be8764934f02040e489e480f301e432849918302086c1074555926e24342aa41bf925a1c3c496888f037d257640786e70f7d1d9e2d9876690af2e6c5d7485190a2215c4a1426b911e09aa4aac92f18aa16fc525476792ba1d9a0dfc927125a1fdc25f8a1f037e2552130c261126523fe18989f7141517ae2f589a68ddb271c37646a1921a26422afc6d70abd0dee35088ff06f52a2e31b86268ed31544507831e891b222424643e99266236c1f4464f9252130c2c480910ed10986225826113d2193a4fac7ad07f61232369c6d313e903fe07f816902c917a630785e88dc7042c0ea84490c4109b6371826d0c9d2a1e497827113751e863d0892a95031a7c2084a77921a24da208c5f10821299e22580f10bfd1e86200838685ff175c3d042a785320a4c15382fe935f042c4954969887225a2302c8890be205943078604922b107c48a44b5896a26ba52eccbb065a32f2343c92f083610044be88448a77106c13782da8a13142429d41cd839207342a88686935f26bc4964095812a16ea44ac2e31129292650e81cd013e02a40b24671809e1eb41c3466d8cda009433844e7809e139a4dbc9b7126d23ee47d8cbc89c317c427045cb83de172c33a44418ffe110251fc5eb10d7225c2e6886a93a30e144e8439b8f2e0e6a50ec0a101360592217c92b02da10ba50ac4011269164e25f85fe8a77164c3e8853a835f233c0d749d393a617824fec70f141525763c08a42912b097c1644649925604ec02388948abf27244fa4499849a192424c855e900324b446e85cd104a29720bbc35d02ed120e241892c8f3b1df446489308f3700b440041659256058c4ae81648ddb1f7c37685b686970a341a5445192161e6c3ce845106ca1dd24f6c5f1061a277c49549e3861a17c4495822f042521ee285887a936f20944db49cf8c22000c0ba42df85be040414d46c792661734444885d06ca1b1a4dbc8dd0d4d213e1c289368f0b225c427422d926e1e14116497f8aa2189a42ec9330b9a222413346958d2a1a2c353484590ba0a6a365c8450d95245e44287be8f7b1e4c17e40839266020c0408a0f0f7a195c22e41db80ca076a0ebc1d703a9213e42789328f0f251450a8cc48a3314643e888ef0efa29244ab4577926e20942bb46f38e2a1bca3bcc7ff097e225c39b465b8302086c42a4449889224d232bc93102aa0634213877d0cad0e7e1cf8b5506520cec597897f16ad136632d892c8927124c49b41af89b224aa0d3c1af034d108649887ff0841017602e892a8e6b1de439a43ed86261e1a125c147049504761f6811c9003003c40043a387da0e8a108c69f042123960a089b69143245c499489594ee24aa294c529125510261508408879b201c1e646558caa24b2065c0cb1251200e35889ce8e4f0644393470b8f5a2282353c9370c4e278c2c741fb870207ea273c4e712510a8e151870a830b1a9c4014077830a01da0bac17519751f1600d80170b6d1e4e010801d0b6d1dce495812110991da611a86b103a91d8e0ca87768dd3154446e8a0f11bd13ee27e84fa8d33239449640c7843a031a319c89511b2))) (q (ReplayFast.packedGroup 6 0x1ff665d8cbd0c221f642724303860621e2332c66519351b265208a428c17184430586c88f7b24b461f87fc8ce71e3c4878492859b0b8c16645ef9252204447b451f8a3e1efa045c08b03bd16763ef87bc8a9b0a3451c41bf924e15342f881be8a0717bc339439790a6140c1cb859c92ab30fc496892f18aa16fc50c47fd9892255221dc04f0875199628983008b6b19b45a58a070b6a19943fe49a38fbe271c4d144eb904e13aa16bc6a905ae1ada4ebcc55125e29944eb43019896317c1804a5594d215b2527ca411459292e010801f05a129060aa81870939064e0c88193093928ae00b801905a1275e50b8a69128918ae49b862b13ad281e53f819c9347268c2db4859921a2a4a2cecd1d1a3e214c43388590b3927fe11a855293f7347468f87dd107e273a422cb2f0fbe21124f0c7f706cd1d9e5018767193519ee33d8c9a93af24344db48e5971e2392332c6830f3e2902283c6650a0d03460688a4293a308bc10a47fd972e237a047c08f050d141e28382aa8eb71ff43ad85e0933b153448783aa8d931b24308496b84ee1c2a425ca651095257665d83351979198e3ef815e8c1b1834331494598921e02472ca4111c9247e5208a54922f16cc33d46c98c1a1ae22e3cb830d9107c615085c6823b07c408e47818d361e020f8c1f11399238e277888490c7005c47147018e02218a1d5c78f0755245605983b092071cc41e789b30ae52406011892a8f7b176c5018c41125a28b43de83ee91e32e3c0128a4e9007200c683484b942e212c35f48e5972e237e01289cc91832dec40641db86021a62042c08503b522c62fa887689a7205c3f443db826e0f6a115c92d0456134a1d5c7f7075522ae62585b2912b225449640ad815a2a12446c4010f851826200804d06f21822441c92f051a0de434348638d9a1bd22adca2b03bd140e68e88591a3d1276281849d125a177449742d185a2156c48f4861926e1e54455485794d60b5c3584845944a1dc23e0c1e711e11e0650b86bf05af1e0462f405985b6267416b404392520de4021402780b2009c0ae478b89de077c048891689f324c43c584f88dcb144c5164049925604dc42680491361176637287c08b27225c2c9429d925e0054009829d14f5171e14c828d0bb106762e3819d16861d72418c2370411205641f88028aa72a6449540e78aa6039c2dd4105820a32ba01ec929015602d42a0859b007905de040817681db299c076480d94aa00944e64803928a273c66147c39256013411b809c8f6b0cec183866d165e2af4553822115291e763ae8b2f04322a543cdc929157a226c2da41fd83fa249a3c6c7710f3e176a3c2c12106dd1da63d683fb10f91d3649a83f507ad16f644b85bc85ef24ac11b890285db0bb417b84ee85e7291c54b42ed85da0bca38cc69311051b2e5c780250d932e5c1e442cf859e0b1215fc2bf033a2d0c51246818d0629044f08b2e818b1a04062435580161a4c348888306a90c0e18383028d7f31ec45846b798f62302358cc7b0d7d1aa663c88c08d3b1aa435b469b8d5231922a2c5450d6d0e7e1cf8b8686530ca45c3469386522e22005c3290015173e43185ce8bb7218c2ed468390c62e122e3c9fb0b8d19b64fd8682857f0afc2e3411d823a19b230fc845125d0b7e16f892a864b0c9449b454f902a153a2e5c015122905460a886ca8b63275c3e1458194fa249a28dc70f11bd13fe406892889eb1e344ae4441888224b226bc8db0ed103f607e892c891b209424644d18f1e1e72253c78512650a46148879a84970544125403d807a24a21bec37d126d11fe26b892c88e71e2c28d4411911a24043fc84728287050c47243ab8e062182062c69101890d56523838c818b11fc1c640bf911e242c387887680ef01dc5a1839e80ef01dc005835500ee02fc06285e3125502fe3498407176e02fc49b4355970e1a442038bb706a9087e38c821e86ab24ac2f1893701b624ca183c2bf0d0502fe05f80db126503160628407176e01dc49b80db1265038645d873281b7243441286fa818b086c5bd8077155e060406289370c3e24343da82bf13f62afc55486b109c1031606283ab155a0d544f1893712562a545978307057e27ec55f8aa901b624dc312871912be11bc0988135126e24c40408089083e22ec47780e10ba1036e245821f01b6222449943ab8302086c55e82bf060e24ac597822f0242084a10fc4d109e9036e1c2846f0ae503160c08a01125502fe2f1892a80ef087c19d8329001601dc2e5892f017e0a3403b821f06760ca44958b43018a0c1c15f8abd13fe081c5518934818b2abc5c4868d084a220c5c280c5126e2434315828d057e27ec1d58abf15521e64559880309fe1042062c5b1094e1e4c06285f1126e2434315828d10061a6c06d86c90b01031649480c506f21a1c49a45cb96f62e1c348868d0f660c1c15f89fb157e2aa449b86ab0b072e3c01288568b032acc503441190620c4a060c1310e6502fe03b821f018201dc10f833b065202fc03b893712d624ca05fcb8f0d2600943468baf17362e1c5c48b7b060e24dc31589fb15521a7415f8abf125e24ac20885810b06292c14689370c5627ec55482bf157e2a3449a80bf0f1e11243a689d0818324a455e82bf060e0cec1948b89155e1a3444187b301822dea0f8c1f10f8a271c2e54aa584be0c7a060c9110181) (q (ReplayFast.packedGroup 6 0x15322f2c72901ca1792503c5d71a22033666785dd0d521b0c1b186db01992606194800a819b0e9c15d8ca7019925d6150896b86f2129234ccc4b0d36215c43789ef0d310d461a9835091cf0604044813d145121be16b82ff8d2223dc0de82ff0f0521261f786f0904f087417245138a2629322d2caa7124e24a455e85a490272a9c3ae879b0b1a2cba2adc2310302007400f87a912ea156a3cdcaa70f36249a372c5b710261b92410ca6b10ae1774424442b88561de23f4c9c10fd120065398a188fd31ea416845c58bae251c2e242fd85fa164238dc7e919351b86474866a8453060411446df8a020e6a09fc46b027e125a210c42708411b76683885305060e9c1f2886f030519fe23a881881ab03542894385870a0c92241c92d0dae225c24145a591360fba295c971128e130a287c9471a0a130e68388530506200c37044198c22182c2e48a9a882f23c4516411992e210544a38a510dd60e9c682811906fb200c2d2436f8d66281a105c35900220d24182820a850b31544978a5507dd0a0e68886ea82bf057c2ed427f86ea14aa127c4291a42105a126ca4f0af508263488c93037a23dc64d8783148628ac2bd41e1999e23da0decca70d2232bc36288f6836324d468883bf1419014653f805102420dba0d2cd13057634942d241a1925208dc32f405180a21cc449b8a7f126a1c6c53e89330b9a2374444864d04ce19fc06181a110021df4473868906fa1db421989810b1e112413f8365051e063c117810b14c6069414c850b0362091c13d8361140222bc43e89c90502217c413896a834b29fc499871b034224dc3be822f11ba0144398858f11121734344881f0411068649b893311ba0144398871b0d4e2aac49b893311ba173433f888900a21cc41338aad049e1b7436f850f08320a6453f8a7d125a0a44498864d0e36063c318862f137a0d94285898b034a06840d8821b049a09ec0cd8a01026221f42ea896b07020de414282830986078442f81bd10412ab6499888900a21cc438d8a7f103e24d4085822f126e23742e6864d14fa1004353818f0c4a08243ca837d02ce1d944d08a630c1209bc16f4aab926e24cc46e85cd0cfe1c6c02887310d9a2aac38889bd0d4d2aae49b893311ba173433f86cd14fe08bc028873111121c6c40f86a704131cc40c7863104120f4c34b43cb86ee11841e54a8594ca2a1253eca7f1266222449b822f125e1c6c0288731136e18c4317850b103e120238dca7f08de08bc4c84051926e014438d821b03351c6e499893711ba1c6c41286a694f30d942b9471b88de0144117871a948320943a24417882e060c08c46658d86290c1b18664931b11ac23789ac921f17b422846658db6326c1d389a9121d12be597819d06761a4c3d98a4714ca329c69584af0c6a2d0c3324635994e1e4c3ef82fd139e18d2322cc55194e19123f4c3010f791cb6477874f0e921fa43964973882e060a470c7970f2a20764fb88428c6b285c53e4455818624cc2e688dd0c6901464998889126e209402888e10b9a13dc0618455125a0d8440e828d115e19344af877d026a25ec49a810b080229e44b9876505f6298c4e4497394fe25ec2378990903b24bc53f897b126e24cc4448137027220942b9846f1321014609c8137126e01444858933104a26dc4c687448c8b31244eb8c5f0d2212bc0cfc36319361b6c52183a71456290415d857b019901464988937026e04d40988139103a296c23789330b9a23744128889136e13dc3a286310c5e093c147819f0c8a014240ec92f14fe04c409a8931083e1154496897b027204dc49b8933104a22242b9846f103a0a4c4b9451f91de147a53ec6c114f9115649b8455121604e409b89fd1265223665789a908260ffc446490f857625c44874a69874e29a2505c183057511564478135026224dc50587110e0a1c344de892f1266173441289b708aa11bc52d8930941729fc09b897b027224dc4998a0b08de264253cc937031e065453c894e95532d545ab893b0b6e05e41974a9994a2105443c408f925e24a414e808e8fe711243f94833891620ca546ca2d0de11e7e3cf819c894334ac250491b9522246a413c52711491a2649988270d1116b6518857b0b59252e354894b05ad2a165358857129716fc4a5494193161a5a197c32b065e2502527ca4f0ddd200e68889351a46349468e8d1f0fba344c1e3880294ff18ac4994a7d86c60cd253dcca7095d286636189a907fe2862506c6db1419281e1d38a0694d3169415d4a678d8626a447b479f8f3e2a42181c2bf0f3e0c0a43cc6eb10f11b861d386e0921f281448743358f062862066c0cd03050cb662a892f0d7a29a42a24173997632f40ba8335065a05ca51cc6e70fd112be3488caf06c612bc50cc6db12e228361d38a05140f0aec487cd230b49241e3c188f786c625c4446c6db140a21e61d38d230dc30f942d2c4a103050c3e2d28cc5061d1036661840c8d671acc37048538d66345a3adc9070dc11b1665a8cc88d2332cc36244af99663322005c00b0d210e9e6aa83a68853355425741839aaa10a2076c18301d918262248a0c8b9f2ad449b44bb8eb624b2177c4bb12590bb617782ec8b9722344954549851a18220a8c00f0b9505260a481508a07152428143e18d06173a1adc3e106b50a4600682909097212c4eb4683833a1a0a0bbc21b02ed) (ReplayFast.packedGroup 6 0x24dc4998a55056224bc0f7815b945204c40ad41ef897a06d40128bb716f62a9c52a8b2f033a2e0c5c78b97139a19b419487b3148e30fc624869b1302101c2a28857124e24dc49982b118ae317c18881db05ae1954494889b157a176c4978935080208bc1e58d11194e34ac667892d112e12fc4ef89ed07be0f6409a8131143e085c10e891d083e170c3b089e106a611fc26c8469077e140427e8c9303dd0d9e39f836e856320944968897097e24c442287ff0efa236c36b86d50b8617b42de8499070506d60da82b108d61782158c937126624b41fc8701112e209438282b108de15cc2f986f6856306d449b892d097a29541fc892b126620943828485113e2a9c4938b430f3a08dc25f8897097634ac5db8c3f0cda2dec4c0840706522cbc0ce87b3148e15142418c93094624c43808ccf170620c41ec813502620c342c9841f143e15d413585c306ce1ff44aa8655194e1e0c4b884150a1e32bc64d87bd01a6230455f862d056215a43cb863b09f50fe64958935036a0a74493893310320ea449743c799260df464d8c57125e30fc4968c49033e317c1fc43a9811222ec551437d995e1954362836312e22814375880314d1098e49888db0bbd06d60da846b0eee24aa09fc13708d604fc23c41b5897a29545db8927165e2a9c1888abd01a619b45bd8329033a1ecc5238c3f18921a6c4c084070a8a215c4948933125a24dc69588250752324c4a281b5124e24cc49b8825125224b41be87050e02087c37b846f04c506d649787bd0e0a1c0410f8c9b16861bdc2378d11124e24cc3628655199e25c420a83a91926226c5538ca7195e143c65d8cbd01920c543ed85b70e0e07d40da836e84c724a410f892d0e0211d440b870504c624b44958929043e051c2f683c70ac21e6439642638ad20a3c23882630736147c2b1874b0ca50f1e494821f125a1c1444b84bf028e17b41b3856086fb329c25e8a55176e249c5978aa706222af40698929199e0f1c2378b4318ae2a9c493889b187e312462f8a0d1a2219b45bd8329033a1ecc52389330752324c4a28d2b0d362604203854510ae34141be89fb033d0f1e65384bd14aa2edc4938b2f154e0c4455e80d3187e19b45bd8329033a1ecc52389330752324c4a28c490d362604203854510ae24a46678b4318ae317c493889b154e283449389331032195462b8d2b11362dec5538d050f0e0d8c372886a875324b444b84bf126e1ffc3be88db0dae11041d4867e86fb249c49986551a2224d4695889b126e30fc4968aa71a0a11cc1b18c9319361b1450c89711a3a347c1e287dd140a0f1c0fa86eb0da228b41d386f106fa0aea3c3c9271266195468889351a56226c49b8c3f125a2a9c682847306c6324c64d86c514ce25c468e8d1f078a1f7428783c703ea1e1a40cc937126221143be88db0c722062261c6c5195e130a52ac785125521e63628caf12e2251c20a836f94a221e4237836e947f175c6488c9b1352329c4b88caf082a171202cc04500b1035655f89290f8a03520cfcc931892251462f8655033e29ea465c9f9192631244a288ca947332bc28741ef893a258c52181ef1936280c3628a2d12e21cfc54c4967945a1cfa4b1c49d139e290c64d8783118b32bc4b884150a1d18b64968705110e1f7c4e3862c897b24cc49b84bd104a24b42378927125626dc3188785094d130e4b884c2897b24b44998927097a24dc412896286eb0dd44944665942e19921d1cbb707461e14597486b9a0a24cc64e86c5195e25c42618947118a1cfa25ec4bd14520c344354963925624b449b89271252122c3c284a69197317c104452b995e14aa1a6c4e5069920262b487610e8224ba253c933094e1b3440443f99a3a347c3ee83f9148522c63808a3e836b06d439f4829905222c244ec5410eed20261b2886a8f0f1b4454647438bee1c4443b473f8de21e1a362ca610d89195665386908827011c32a424d8826093452b4617925622ec54f45e1901224aa299c617069911ce496873f071e11cc4fb42ef809e14ca131c21f102e20944968897097e11fc13185e105de11d43a1873d14a6134c1258470908b24b4498873f0dae1ffc46d84f913ed19ae44e866a8fe7118c3f984c8901b2a9c55e879b0f190ed60128b8f16f62a9c4938abd0622176c1da81db96f6290c0ed8a4b0326295209fc22f027d03465978abf12520344506406180c224a23a0c8170f2a28e237bc8430f2e0c92331c359083e0d3a030c6f706f20182069caa701a5133e3a5896281a70f840698b7b154e2cbc0ce8b83101a133c0c889a28b2b270c544896682bf2cbc5538927108a057a267cb7b154e2cbc0ce8b83124e0f84331880c86cf0d9c3a085e0869b16541a643758b2a232a1a6c4cf06990d461ba8350890b26b4447872902721212539c01700321a1a413c217104d022e045829a851724bc138828b05b52336150846b09490786237890b03c114ee497853b05352196432892e8a6f24bc494804d0a6e233441141bf924e1a7c0df4a558dda23c2487c98f12c90f865bd8b2f07c200944e646df911e243c05f46c98a8217dc189847d0dbd082643786c90411293e5bd8a4303b6292c2db88f08dcb30fc4968c57125e32ec65e80c906621f6c3724a0d9486076c52581930dda07d2220c92d0e1a1102402c21915290806100896a8e5311bc402454d86f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4d08c410f16245c010801f193605d4522887886f7119430d4331845e060440b893100021b9c334878b0fe60cc44ca83090686274a1b3c9370e820c921a9c18108d61dda1a3c935021624dc10084931232238a1a2c78f0839066e4998927125224ac117821f126e20cc24588dd136e222431784710a16059c40f81ad03350756495810b045e1a944db85cd1112063c201881f0426075442683870122052c271804f0bfa159c2c44303928e05ca15cc30312550ac63c1827711ee251c68e8d1f078a32bc42d8a350ecd041e25c84f0813b24ac1c3809d020e0a6c14b89d4854324bc62a8a84850317cc4a84275850209d4385429f993628dc0b9427792e2105468286dc849f1acc1274195930e09a40ca4251954e249c4948abd1136176a115cb431256249c494889b101905c6460817107c1032e0c080ca840324dc1588620837f329c14f4105926e242c41286208197032c082862b1265032e082892d124e032c0df8937133a137c497892912ee24d20b9c9710401032e4968173125e032c49b8933104a041448686fc8403105468281a482e724dc0828173125624b40658933104a24344438743124e218455085cf13ce1eb4100804d046e065c2a9810b126908063558928832f170c21e4173926e0414065890d1266249c115892b125a05cc1bc820112ee24d20b9c92b020a30fc553866d16f626041948b430f3e1ecc3468b830d96151449989370196243441282a10d4e236c64984a30aa2249c1158b8f172e0094667892d12522af43cd889b0f1a24e462489450d36094409180f30f82118422d82d104ee290c64d892b0242333c6958937126a34444dc884d0a5205bc0b98a45032d08060268887104a243421e80db0d4207c44fa844b068e080416c81cb08c2116c1764277925a317c37e8c5684a324dc48688250d4e236c64988d704a234ac21e84bf0d3e036c24684e10be220f43038c570d6a1ab46828d1f04ee317c22f86b91a221992150c1051266032c49b890d125a2094443874308fa1a2c275429f8d822232065c92b020a032c4938937125a26744978935026e0a7c5518928853f137c49b40cb819624ca141c691119623dc2eb878284a32364449837a834b341c4298283074e34440d2422b925a24dc49887ff0efa098c36b88db09f2221c37c89610c7a1eec4fb84b5057104666498ca7023208220cbcd05100105fe498877d11b610820adc92b047602242fd805c8233347468f87dd148a20fc1598962819724d449580cb046e26ac10c81051256032c08c892f124e24ac1fb8137136221340278937125a1c042358897097e1c1428184bb08fa1a7c25f8937121a0f3441289ed11aa1a9c303889f11ae138a08cc46b12ea065a065c17f08d6333c49a892b026e04144e8892f125224dc496892707ee21340a5829f125e24ac1178137125210ec08289d107ee21340a58927125a056c0658927020a24a440b81d3126e24b438084b70a82225c34f84bf015e094448688250e0a2354243822b14a61d4c44f88d70efd032e553866d16861e7c3cd8abd11361a0440b854101962e3c5cb8ca70906324c61f8693001610943468c550b7e1af425180490af61b045bd80250d9620344aa89390f061ef464d8caf1a22046214fc48b116105fe4958927020a11ac0118931054212941b9837707020fec49485410d3e24b425f8935125604dc091822f1362213408589f3009e032c0da817f0be2181a0dac21d0b2904164938933020a0d4c49687f7112e24dc3c781b5125e0a7c52c890b0e1e209426f87ad1256207c42189290f8608dc02688310a8e0de41a287ef0cbe17941c8429f853e24d21a9c92d112e1b342bc429f836a041452a829e856327a430a429f925e11ac49b8927125a1fdc49984bf09be126c15889290186239c0f7c305053d06d64938933125a24dc08281b503db1c04381890b104a0eac2a38842836b24b40828927126e24ac54384df12510416082846b0eee24aa0adc4bf0a65041625e81b5004a2edc5bd8aa714aa2cbc0ce8b83171e2e5c4e6866d06521ecc5238c3f18921a6c4c084070a8a215c6678933125a225c49389371a56209408284830e0a324c4958945045e1c040ad846f131a15cc39c8353103e210c49a8d11113e17b4085867103da1e5c55187490e9e24a42b4851d0b121b843df41ed8f7a326c6538d0506f9056e25e81b5004a2edc5bd8aa714aa2cbc0ce8b83171e2e5c4e6866d06521ecc5238c3f18921a6c4c084070a8a215c4938933020a120c4988c93128a195449b892d125608bc25f88970e0a12ec5a188251a56333c6888ca703d2056c24289ed07b21ef444f857504d6287c64d87fd0d8a23120f4c02516f62a9c0ce8b83171e2e5c4e6866d06521ecc5238c490d362604203854510ae251432a8933124e24a444d83b519361b146578971082a143c65d8cbd01920c543ed85b70e0e16941b341059256249c49b84bd1266295415881ef1a2224d422d846108de24bc0da8ccf165e2edc1178ca7020a0a741d44105987e00945bd8aa7033a2e0c5c78b97139a312462b8c5f125e34ac33683290f66291c34d8981080e151442b8933124e24a455e83111136176c0ed8a0305ae19541e38937104a34ac2eb877d11b61e0c0b3897103ce07a40f68104878f34141e34353900e18ca082c415020a17120f7c92b124e) (ReplayFast.packedGroup 6 0x24ac08582f6811b1ea44484009926604344988935125607b46498bb7154e19b40d68b7b065207cc597819d0f66291c0628025170600245c78b97139a1a742518935021a06044958ca7124e2d0c3ce81d5111224dc4128d2b126215cc18689e313da2a8c10e821708c231544eb8655020e333c04687051882312462f81db19361b1465781730e7e251c65d80c912ba2aa40d8408d819604340ea81ad154e249c0c0892b16861e740048bb7004a2dec0f98b2f033a2e0c5c78b97139a24dc41288890ae60c344f189ed08c219b419487b3148e324c49a8aa313ae031434e84a30caa041c667808d126a2a8c62a8217043a06044958ca7021608c46958c9312622edc49b844911861ea40d481ab013a1eb41f88839036a310452e8c490f06317c527829e811b023462a823108ce329c0858d2b1a2221fc2018739113e234c2ad8a45033e24dc41288890ae617b42f984710c36236446b892709d22a9c3368329165e06743d98a47018a1a742518d1101961c041b281a3038207f455f8d05095d067e6208d05033d07b6497829d075106c64918416820f032c08681d5035a07cc5538927030224ac5a1879d00122edc0128b7b165e06745c18b8f172e273433683290f66291c6498935126e20944448573061a2a8c4eb80c50d3a128c4988655011a31542f685f308e227b44f18ca7021608c469583591a220d0c0f68717101e310443f84030e72312444f867111a6213462f855b148a076c64d86c5195e041c22488c311c606a407341078c36235c46c84e90362151c0e887ef0f7e1fc439d893d09c631b44788a2d049a1bbc20a836f061e103455f857b093e041a0d8c80f104a22242b985ed0be611c42d081ef0c861b9c19884f5071207fc1ce408d926a24dc41288890ae60c345518c55030227b423089e3042e08742f685f308e224ac653810b04622dec6958c9312622edc10086a70dc614d453888ed11d2230c46c808d0fd206a40d8892b08f6042c498835906861c5c190840311a506c6667809d0f5a0fc441c81b518820adc52e8c49127a1e0c62f8a4f11e205cc64d8966813b0604118892b08f624d4653810b12620d6446982df02ea097c3c1831d12e234141958415036100260d68aa7124e04344958b43176e19b45bd832903e62cbc0ce87b3148e03140ea8889126e20946958c93126a032c477809d125e0cb42b984a30be617b423886d9064a080446b88d90e021c5437a86590cba310439c883b0012341468f84e9051e24dc47784f4851f333c62a89f9125e34440658aa706ce18d43228abf074507ce3c2892a813b24ac11b8889126e23bc412893106b20a341bc8401009a15242d486d9040215440c786390c76027414683790b5224ac44488250a161cb443f409d858e26ec14e844f04e60cd422d846103e60a3c1a783091176027410983870342209c1d683af0886132219ac83112d6262c40f428f925608dc4c58a1b103e172c29b41ef911229e20d6c1d5021a24c449b80cb111226dc118862f0c62063c46e8825126a24ac0d6892b04620a341bc8aa304d204c440f898b0cc506b6497850b0ae61a5c4f18795035a059a0eac10d150e24aa0d2c25d03dd043664980cb021a24bc2ee8c57154e2af4493892911360ae43368693176e07545bd80c50d7a128c3d98a47170624cc688892b16861e6c0b8884b0caa1e146828b2f034a333c1b18ca7051e24ac0c0846b026e277a147cd2b051e15ac3e28793078a05d419a41a5925607543c28b2f019624d4086892f1a0a042c0128c930bba315c5538abd124e24a444d82b90cda1a4c5db8b7b018a1af425187b3148e2e0c5a1879b02e2212c32a8933126e137c6208a3319361b141ff81a506a624aa0d2cd2b194e32bc0d28929102224dc3c78889045e209447782010cb2263c2cf881f0ce226b20d2cb8f0456280c52686ef14ae0694206830f197632f44e387df09b90a3e6538ccf19262edc688837d1936211c0128a0283ab24cc49a8931021a24bc1478345126e1154495840102960dec69581d5194e333c6498aa70cda2af4493892911360ae43498b430f361a04212800b176e291c2058a970946315c5c785b51096122c6888937104a324c68284a70fc60df21bdc92b045e09a4235813703de11e21a2c18f136e24ca0eac927051e24d449989290a86204449b878f0916237441289b70c3610443b2862f11da23a44c587ef0fe20752147c93711de15dc499414b925608bc09087730296084a0cdc799068904366498bb7154e19b455e89271252226c15c869303362dec3d98a47018a2e0c4958b430f3605c434e84a3126e24cc4128ca7102e24c406583591a2224d410f8889021a24ac23581810eed04366958573061a17b42388367171e00940c0822f0f0a08ac50182131896089c3c08655021a24ac4948937104a087c44485730bda11c41b3810b045e0c3440b87170a861fbc43f84030e721fc43fc889f0ce2268419889410a3a16242cb849f06f50436667828f0a3a14f408687051882245c64d8d0506f904364958935021608bc0c08929043e24dc41288890ae617b4238830d102e21fc2018739113e19c442689a108ee162427f8597093e15c430d87650d76238c23281eb0b5600143198391021a24942e943918a62159c2e484890bd10a3e495810b126e11c44128ca71926142c14784030e02)) (q (ReplayFast.packedGroup 6 0x67c69581a5027d068e3c2892a83430094128869d1406128c625869b0f0219540d081a31252205c65386110f0623dc68f8867072e12a428b874b0b11068e00189c7074204620d0c7dd0fbe06461d08208831b34145978b8f124e24a444d8aa7157a0ae45a1879b0d022e5c49a892b021608bc6538c93176e19b438c8a4706aa002449b890b199e27ac2378d11023a122c34e84a3094e21746208c49128a1a6c32a818d0006271c08c85230b6506365978b43001224dc4858ccf120a23f42378bb71a22249c33a82b10af6106418689a0829724ac085822f08020d64146814b0ee6154c0ca814f029a0b4c4894173926e002449880cb12160d64146846f0f320d2205eca530ea22102030c935125608bc13480cb08de06943b14029926624d44958401126e05cc46d88ef0efa253c31d8639001227ac06581ab051a11bc444806102e600a44958927126e236c477877d129e18e40c7818d0ad21b3c26387cf0f961f4400488ad0432089c44489eb120a23f4237845d097213944f6860080c324a4030866706f22a1c02689210e1202f416a872d10f5063649b81730efa236c014893511de253c0d5800908de06340c8417196f624ac553866d16861e7c5c18abd0f3605c20c8c92b0802063c065828d124e24a4030866706f208dc2a48921100a185c4df81a1017a0f645418581056a21b20c6cd05126e05cc3be892711b600a46488bb7154e19b44af8b7b065224ac5a1879f0f66291c0628b8311de253c31d86390356333c2eb80cb0bba00242378d11010e315c54b8ca709461b041b1818d10e227dc6958c4113f2285c3c1897103c2143c1e28caf193628cc40988c0831b05cc2eb80291922257c5bd8aa70cda0ca45db892b16861e7c06287b3148e249c49b88db11de1df44a786390c76021c54b84a31a0a329c3608c570a4224d4200818f001227ac48288fd01960a342ee846f1a22064462089f9142e1e0c0c68379150e08dc4df8d2b07b214940d181e0831b34440d58ccf194e05cc2eb80291922032c2ee8bb7154e19b44af8b7b065224ac5a1879f0f66291c493893711b623bc3be894f0c7218ec0438c57188227e450b878312e228140628a9709461b041b1889b170624d4200828d001211bc55e879b031a05c45198c9b195e251c28788031a0e34ac6898873049e219c0df84b10ead068e3b58866810f1bcc5114029911224ac49b817311b623bc3be894f0c7618e40c7800913d6032c0d5828d08de249c1ac896b12521484014853f101215a400884a5115a20ac18286cf11760e0411385c9010e27c43e989570b3e222c3d187a5036500a60d68b2f02e6175c06581ab194e17745db8aa70cda257c5bd832912562d0c3cf87b3148e03145c18937001211bc146896b157a1e6c4938929113605c434e88fd120a00a462b8a6514d61b0446d88ef0efa253c31d8639199e34446828363036221c44fb8d2b034506c60d58ccf02e6175c0658ca70bba2edc553866d12be2dec194892b16861e7c3d98a47018a2e0c49b800908de0a344b58abd0f36249c494889b02e21a7447e89050052315c5328a6b0d8234141b181ad165e148449a840113d623bc68881b11a56032c49a81a5037d06c60c881a394661aa40d141919112236c3be80cb124e0fa43bc827905d606c20c6c929031a064445485090fa607ec32582ee837f04fc49541b184a616c425686a311a106b60b980cb035624dc004846f051a236c477877d129e063c1054029925224dc46d88ef0efa253c31c86f30ad200a20d5c937121600220d1cc411466315c336819d0d261ecc5238d05050621ac1e28512833f324c2518655020e07d45ab83c5138e182c4834185926e18943144173819624c4004893712160d64146846f12560d240088305117608bc24b4029911224a4290893711de205c3a0872d09a600a410f837504aa1d2c39e86af0cfe194c27f8a5310a2183424f41079926128c62b884b0d220d8c42386991936347468f87dd195e205426140299252133c2694009820e00a44958c55125e002449b893311b62a9c3368b7b13020ca43be85d7176e24d4493876d0df220944b081810de62e3c2c1876511da23a4012822f02161e14523847b14c607ac597840b065a0b440c28889033a2e0c5cb89cd054229940b9818108d61dda0b9cd2b0ae607bc18685ed034614041098b4302e6089c3ae8ccf0ade31046248c5f03b60b5c361819f1062329c230878312e210542e28caf193a28b4478893b127a0adc0da419f8bae2a9c4938929157a094444d85091406268c5168c9d13521644181402981960a3400489371266236c3be89350eda20940c0876500520de44e0823110c602744958aa30d0e04e42dc4029835634ac5db8107154e19b45bd8329001224cc49b877d0eda160c5238025171e2af4493892911360ae45c18b97139a067c59782511406312c34d898108161a7442b831111b624d44128765030224ac5a1822f0216298c0f5850913460e840ed82d71a0a24dc3be893311b624d43b688250eca08bc0c0810b14c624a449381eb0a121c1c23d80cb051a175c6888a0709be00a43438a4d068232740df41ab830211ac3bb892a833f1e144954107820e24ca0b9c7f5101e1c5c2a587ee820f002408389370efa1be43188927126e1df42e68433111220ac086c6a50501041e3c2892a813b) (q (ReplayFast.packedGroup 6 0x291c19684a3004a2e3c49b8785165e1a0c5cb89cd13ae195418880091216333c62a846f1a22032c682809d16f61e34501830119361b1405e8009030211bc3bb40bd9a5606f413b83c50e7e2d0c142409d99262edc553866d157a249c494889b0572002c1aa80290e32291c19684a3004a2e3c49b892f0f0a2cbc3418b97139a275c32a80091216333c682836318aa299444489eb030211bc688893509161a942e688dd10ba22842538c411892317c04e8d2b194e0464141801914561f744e78a43017902761178929102e21cc09b843b113a1dbc1248a528017341449b800908de00a44858927030a324c553866d157a24a444d82b90d262d0c3cd8681084a002c5db8a4708160cb4251892b0f0a05540b889d70caa2dec5978ccf18aa032c1b18ca7013a347468f83c50fba20fc0fa89cf027d027632a8bb7154e19b455e89271252226c15c8693005224bc5a1879b0d021094523893712561e1459780091216333c48288fd18aa11bc68881e1013a0a0c3c1856b18821f1425f8cbb197a15ec3ec87d50699061649581810eee34aa0aac521005224bc493821f102e24dc245815482ff249c014892f125205ce49b88db0efa087c379867e82ab24dc065893108aa249c3528625005224bc1ac800913d623bc2e688dd030a22243cc879508e217044ca824b09ba1764283413f860202f63c18c9b0a55027600489371216333c014846f176e344417f8c5501960c040128a02805300a44994061802e156a014c061013a00a2030c00908de1634014c927126e24d4004846f0052242c030892902aa05cc59780cb027e324449585d7176e2a9c3368abd11360ae438c8a4706aa333c4f58b8f1a0a04345bd817103020094128869d0eee280c2518d2b18961e0405e8ca70d861e0c64d836312e228e20b9c785125504fe1468359002219e4182813e82ab01840658009126e242c146846f126a24c41ac80110cf20c1409fc92b032a274a030c061013a0024237858d00c102765db8029154e19b4597819d0e32291c1aa8937001211bc48580cb051a25ac493852f06da199c3cc893111b61c9c3e689851a0a175c648835f0462282466789eb1a2224d44958b43013a1004086875d1a560f2c6538b7b11ca0604478869d041e312c25182170f021b041df8906820f100421a40bd8196249c4f7891702963102030c107192202f45978b43125601842eb8bb700522a9c3368abd124e24a444d82b90e32291c1aa8009126e242c66789eb120a23f45c7846f1a2234140868b7b07c20094115869d1406128c62587810d860d8c09f8009126e242c6678d0500c2175c0838c91176e00a4553866d157a249c494889b05721c645238355017a27ac495810d07c21a742518025171e2dec1158a0318961e0436183630efa236c3e68889165e24d4200846f1a2201241088ca70ed623443c18a31188225c436d83b5140a326c6918caf085216b44b983e4827f34ac09f8c41076a326c4d48a6712e20f14424850e827f1df449388db0f9a22243ff86d7071e12fc3d7826302fe234427c89f70e6e1f3c351838a821b2224117893711b6143408686a50b9a060434487ed137a108c4424107817a2cbc5a180610bae2edc0148aa70cda2af4493892911360ae438c8a4706aa002449b890b199e27ac5c7846f1a2224d46538107019611bc485828d00222224495822f13d6249c4398211034a01743b581950922112c28a89890f4e091c45e41079a5604fc44488db124e122c2e68106827f2dec1f0802504561a745018d0518961a6c42b86c106c604fc0a58c41076a252c437886b078a0fba0a5c8db0efa1ffc36b87af0f6e047209fcbb700522a9c3368abd124e24a444d82b90e32291c625869b1a0a0d5434e8b8f01961774004846f1a22315c4f786990d5221ac1e2856c823b1c142154107924e1a9434487a70e561b1a05ec785125501860148009126e242c49a892b16861e6c065846f1262329c6498bb7154e19b455e89271252226c15c8719148e0d54667890511fa34440838b430f36032c49b800908de242c4988ca719262edc0148aa70cda2af4493892911360ae438c8a4706aa333c48288fd171e344449a806102e6052c6958b2f1a0a02f446e88b716f6034c0d040bd819624d40148009126e242c498814b165e0184695817316861e6c4958401194e324c5db8aa70cda2af4493892911360ae438c8a4706aa333c48288fd171e11bc6888d05031a02f45bd80d3117e068205ec935005224dc0b987d701960024485893102962cbc0308d2b1252205c5a1879b1256042c1178401194e324c5db8aa70cda2af4493889b05721c645238355199e27ac5c7846f1a2206345bd80d303d20604012855903ae094434e8c410122280c2518c4b0d361e0432a80bd04ae1b4a05ec0bd030e05544e383a112c502f649b87011a0a2cbc69588890012242c65389271252226c55e8ccf13d600a45c7846f176e344455380bd09f6219c4c28190817b24a440b821f0a9e0d9412480bc820f315c54b81a3165e04fc49b8935005224a449881a3165e2e3c493889b154e2af415c8b430f361a045cb8ca7176e115408e837b1a5624dc494892709162cbc6498bb7154e19b455e889b05720d5438c8a47152e128c62b80091216333c4f58b8f08de344468284a7020e310429183c5119504fe069884b1a0a) (ReplayFast.packedGroup 6 0x1b22002c029001224cc0c0892b126a042c49b822f0d421004065828d104a0d64002807b061201d4013805d040e00443c7871f0e3a11f431086f90ce6039c471405d801624cc4938009125201cc00280750052032c146892b126a100449b86a10be208bc0858027148a036c5bd8aa70cda2d0c3cf8b83171e2e5c012822b12720174157808914660ca43d989810d96102c2ee8c570d7a29944108889091a1a7c6958d1102c619c403580630af634140664027855e22242f8892b0196249c00c801b05d201144d084ab004e01a410388cf144e0042002c937001224cc4958029045e24d413481810216036c3508401104a032c1ac8061000a04c445d8207083e0004138815104ba1d843c7871f08fa16bc31086f90ce60c9c04a8884800b032c49a800b126624dc004802901b6249c4948073125617c4117810b00c20174553866d16f60ca45a1879f0f6626045c186cb0816177462b86bd171e2e5c012822b12722994410818111121a84246869f080220946958d1102c619c4035857b1462341403180cd146613ac0cb81430e4a238423e88fb0bce13842be800480c724a4495878f1022018c045408989d6065c47f406192561004174804513420a2c45d405d801624ac0658181126a042c1178401051a0d642a98045125610043b98219029a05140a782cd133d00a602e8935005224ac1fb892f01960a541ac8933001224dc493846b018e04dc11b819b12b60184085823f0c920224024818113621ccc4c1804f042e0f6c1ee81b506a209fc182841f099a1c5c1a3871301de140c3bd81b9036e0a6c3738669065e0c7204ec13711a50176014892b124e0024499892900ba01cc49a892f102e0fdc0658937009204dc117884d033610ec031808b8d3e24a42a085f1111201ac52985c90c1e0e0a035c4b90175018e0c0822f0216001202ec92b024a11ac4ec4005800a077c471809104a900a60058b7b12562a9c3368b430f3e2e0c19487b3126e002468280290c6e1b2c4c0840b171e2e5c01280cb126a06940ad822b12721a7404e80231926128c493869f125218f431f818f052a0d6449988250be2222411780af00c611ec0f287650aa201742258a1d09e602942c985ff07aa0f4426082cf0e9901764958491038e01ec02e4063924e0024005893312563414014818f126e18dc31f863d16f62a9c3368b430f3e2e0c19487b30d9600940658935034a056c5c7822b12522e5c49c809d1302102c34e80231926128c14a83f502161a7c2f8822f01a202bc4128063026604ec04585510179018e4938009001624cc4958d050052063c49b86370c7e18f45bd8aa70cda2d0c3cf8b8306521ecc3658025019624d40d2815b171e08ac4948b97127202744c0840b0d3a008c64984a3052a0fd4085869f0be208bc06880af111220941ac87a1009602f42a888b901160e5424880ed0896145426081bb097e12cc302889508fa077c14d806b00c60acc18e82ab018609b2045c92b021606941ac805d083e01ec552808a817b24d408583f506b224dc30d876511c609bc12f89190b760e5408980bc815f24dc2f8822f0046324c49a810b1a221e3c0578471199e087c62b884b194e0df464d8a3313ee188a068c92b0196249c4d082e9008a11641e8815d121205f4135409d925624dc00480290c6e032c49a8933031e08bc04e40bd883e265204ec295125604941f18825106e04a41ad810b047a06941ac80ff02ca01740b7816b00f60c24045832f003e0b8c137825f01fa169c144855f132900a6004892b026e008c49a83f501960d644998937104a1a9c117846b0092060439985510216066c100844911c62214137825f035200a2039c93712b62a843ca85ea805316ec089831c801724cc3158009926e032c553866d176e00242378029125e3154005809d16f624cc4958329017a34ac47e890b0e52333c5108131026a329c597819d018a1ecc5c18a47065a04342eb8119001600a404e892b046e24dc004846f124e24bc05e8a211266043446d877d03020f6437985d716f62a9c3368329176e2cbc0ce80c50f66291c19688890196329c3948135026204e44858ccf1a56315468881730a3219fc55f84b3091e2d0c24e811d0eba310406989f918920a8462f86c101a20b5c3c18971082a143c6578c9b193a324451689a5083e035414b80731a0a29140f04119971e00945cb89cd05421b0408c8c9113ae1e0c4b884150a1e32bc64d83011686009450189270efa236c3e68b8f165e2a9c3ae815f11e22afc5aa8b570c26271c3ef861910da1d543fd8464823326940448296821b24ac49b800908de002c0658729026a04c44858931134a022414b40bd950e24aa04ec927013a24cc4958937001227ac08680cb1262002c23780bd05261f9c04489d2817b24c41ac8937121611bc0088349060a22ec394409d80160024237858c801724cc5db8aa7157a249c494889b057219b4005817f0e32291c0148c55126e24bc0a58c4113f200244958785165e27ac08683e118920ed462f86b706aa0cb41508b7b1a0a242c6678b8f0bae00940c0846f16861ddc695809d193a1674142409d8caa0d8c493892911362af40148c55125e00242378bb71a22032c55386c5037a25c468e8d1f078a1f74287883f05f9002e499892b19262edc553866d157a249c494889b0572002c1aa80290e32)))) (q (q (ReplayFast.packedGroup 6 0x24a43808817014e0c4c157851d008e0d74110841f005600f2023c31f008e0d74110802b0079011e14380b9122900f6276804713fe00f2042c07d010a02d204cc93513920bec05d83ba80d30014034809881db028c53640eb90ca005e00b801b0a71015e051805681d320b4373814881cb23cc13040e388fa24da06ac18f0c6e2702069c12f103502ae05a859b015503460158221010229bc276401d802e007400f806c819f04dc09c8a4080bf3444020405b80b6017c05a40c191de11d43134011925600140088937121a11bc0c088a6815b11bc486899a8143242c49b409f8b4e03dc26b4011802224aa03fc931086e072408d8322802324cc002821b012a004403f8889126e20942b9892f017e24b40c080d5019d004603f8933111203443988937000a02a410d893b16aa06041178095015a29042b984950b6e0a64497809f01aa24b426d8711002224bc0548937030202b42db822f1266086c4e38b5716aa05e449d87c51426044407483e905ba0b6c498837302a6020428880d28023030449b80050436054c0ab80a1042a11f400889c51269030607280eb06e60ddc060822f126e116c19e83391386135c0b340c1914e0854060847d026a231c065893081ab1cc403f88890152001410d80950ae624bc49b8a410532060405685b7092a08bc5ab8b5502f224ec3c987c5126a035429d861f0782054c1b980d281ab24bc2db822f03022d5c5aa817912761e4c3e2893504de042c29d861f0b76054c1b9843f01a70e4c10a40d1926e01fc002821b012a0344497893311122a4a068c1811266033e054807f000a24dc05685b7043602543e28889104a10242b98769013e033c2a88a0f11b62534498835d08a60c2418280e108c2116c19e8aa905da0c7407182dc819f24dc30d843504de24d204fc9370efa027a056c21b0f261f1400f865b0dda01b4499844b0aa2222441282668143054c0ac8212813f01fc002893106ba020449b882516ae2d540bc893b06161e5c3ca84d10d2e118422d8a9d06e60e4c21b833315520c8a04dc78f126d026610d844480ff178c0024013801a004c1b84071926201fc19b832280af0c8c02b80711165018648684da808f013c02381d309fe250a025c04b126d01760128b8f16f60c1c194858300c1012e4778a8a8013027c02880810436012c0518d050aa224cc412801d003229145bd8b43073e24ac5db879311de00243da83df0c7618e4548846f0f66031430d8a470f3202640908139165e290444484510532142c4fb8ccf132e315c54b892d18822af44fc85dd0efa289464980870fc2344402e4099813e012c495821b045e084a025c933104a24ac028821b010223bc0c78099009604d400480a1013628540b040098aa2002421688c9129d0266499882511de034402887ab126a09c449581010802062c0c4818f1266209410d808111de02b41db809901a6081409c88c7121602fc06740d380a21eac4958935080204041388081043602b41db818b013202840c4818f126623bc0b28203118e1e3c08240d18312063c2a88009085a296a067c0cf1259027e4778637000a0144040821b121a09940c080a28137027c04d81c2819f020405187ab136a155c2e840a980a20012050c0a1015101de4968c410bba01dc35e40958302278a030c2bf0b8d010652886eb0082018404a40a98152070a066c7890df1032e48686f8818f02041128439039101ee53a807a812b0f9423782ba80eb01d45178a3a80a3014449540618306025403040bd846a264202eca1700b902ee081882280bb00ec51d86c500b902be11a8758813b2cbc19d878300d632ec65e80c90fc21f6c4d1891a812b34143e4408b939a07e4043408994be0b62043c91f11bd01ae3c186c50bae01aa03dc78300bb0d8c4b8805c80eb22ac33d405d940a1d6c02e407398aa1c6a02ec04100ba282a035cc93147501a609c87448077329c01d406786d2088c4b4406387fa08cc1e540619a4a128202ecd230941010669583a680771ac4348402989461a42013c4c50fe5008e1c28936802311bc538400988de25fa002c93700122434002400b926e235c474861a800b2a9c336800b16f626041948933001224dc49380051262324446d877d0bae1f3418c8b8f0b0600944958b4300221e7c5c18b970d96102c0138929045624e434e84a30df217c4444863d0c7e20bc39a8087097e333c4978c571466008c4258d2b0d8628fa013c009126a24dc49980051262236c3be83191256042c065823b104a17c4444876502ce009c0eb806703ca15cc4414027926a24ac1fb86490476042c49b858f0c361d940b3818f151e260c48c809d09dd004649a8009126624dc00289310efa00444bb892f125608ec08588db0196249c41286f912c21bcc3b2818f0c7e18f4189847d07e6142c43a8553009e01041f58993019e238c30e89190766240c01d8999058100460028009126624dc498877d12b624ac49389350216236c06588250df225843b2818f11da23a4008892b125e1004146810b0ee608bc091816d02de05a40ee8a630796116c4e183730c3d004631e863f031e2094494854111b61bcc40b80110a160fb423e819903a6193c2cc85650ace19dc15e866b1101001649a892b000a009c4998029126e036c0044027925e0a741d44005805224cc0048937000a036c49740118de6) (q (ReplayFast.packedGroup 6 0x92441a403f82c21c7408c87e5001e259201ac92d007e00c449789310012058401a846f000a086c1b5892b015202040238889030208bc04a8213092a04f42268861154201941cc816302a2015a01fc92d000a24ac018892f052200fc6828931194e0a34667803508de03340548b7b16860004597833b00222a443d9821b0bba315c03b8c410102011c4448c93171e00940c0822f012a1d7c1e48a49092a27e450b802906c6019c4958379009a17e42ea4067957a28943b889390fc228ec0358caf12e2017c4a38cbb197a03244e78175062a17240d788b480cb24bc146892906f20134044403f800a086c4958181045e05c410940359256001410d8732806324ac023888901b600aa017c3bf00f500ae002821b030208bc00c85730272084a00cc00508de229a009c18110aa007422583a4801b02040f280a311320e92000c00114ee1e144954001926600ac0068005126202041ae811b0aa2088402880010062027c0c080ec801b004c02386a7007e1e144954001800204844954001800a24c41ae893300260204015892b00ce24ac002893101020d740b480131266014400682210056024c0328005126202041ae8169012624ac49980470026221c0158001003200bc0028931005624cc023835d1256004c44381330ae61eb449a8035013e1bfc3b940358d2a1e12017c0e5006a0524049810f125e24ac498825b01660a6c01782db080224d2032c7ab00ca15440a1809f014625b414386ff053601bc017822f039d019e08d8065808e1a9c3c2803f808e221c3a1868b09d6038a01ac6a70f0a1d0c0714019829e02dc0a486950f09003e0a3814100310036499892b008e004c443800f055a0034002811f054624bc38281330ae61eb449a8785105204142098070805724c4499802b031e00d40098047110e00fc3a180e30d16043201fc931007e10c4495403f824e04ac20f4035800a11bc53b80ad114604ac20f402b9266004c498892b005611bc091402b873201440238887000a0c241828785006a047c1518935125e04bc38281330e720554209802b126d00d61828399000a107c296844702d611bc53b88a2802700d4499801301b624ba01ac7851255004e0028931125a00dc040836b044202d44988005125a00dc053817f007e05c41b58065112a004c0c0817b01b2035c033803506ee01d41a780f1060a0a1c151892a806b24b41b58037112a029c11083c3030600d448484ef018e0b9203ac005044204b44cf4067925a029c033800506d600dc44a80d701b205c4110834b00ea24241e18182807f24c4002892d06d600dc0328895002606040bf817b014e0884040821302d20d5c23080b108b600fc4988081125a0dac12e83050586045a01fc07512120f9c01f80d9072500fe0408437088e03cc143803f03ed01d61728437127d0196146892c802705ec002818102fe01e40b88013125a00dc49880a701020dac11080b5051a0c2403a889500fe019414d80df02f101e6053822112620204496836b006e0a34184889500f201fc1a780b500ca04541bb841b0536242406e818387ce0dfa0bfc0e5126104b64958405025a10ba0bdc121125505e6040892d006e0dac0b4803501ba0f9c1c941738aa20c5a0b8c933023b05c40b98005126a2444023817b125a029c1b081790be2055c44487750e3a1f9424a848701c615440928181023a07240d384ef150200cc0b48235135e12aa0bdc911008e1c3c3d841719266011c00f8021003605cc002893502e224bc48885f102ae22240f880bf0e3e1c743f28495125a121c1b0861f067e027a0bcc21b000905ce49585e3000905c6499800501b6178c495405780ae0c7a044c089125d00660b085a2802f006400b409f824a027c49b416582c205920b7c21b000905b64f2893682d7198449b4169843602d2004c005001224da09ec1610aa903ce028894c80eb062c328407380ea01ca074c0510cb5039602880f2818b1ecc06282f281a704f423640d1968602a42bf40cd968602a45bd839e80a3014400240a780a20012038c9370bee2434499882502d224cc44385f70bea2434054892910d201c449985f70bea243406680e908f901c6498835d010201c4373864080e311f40538313101619841578449129203c41548071055e0d7449488170a3a24d44c180d301a2139a038c071089209cc47a4071902e14741cd817b0f8e08e4038841f01a60a8c22b407192660c7c03880c301c905a641c873900561c0423e40d581aa24da067c0cf126d0186030893682cb243c49b40ad815a24da0b1c265126d0306060893682c323bc49b40cb819624da0afc77d126d041e083893682b71b7c49b4027804e24da0acc77d126d055e350893682ab216449b415391c624da06dc0db126d02fe05f893682a317ac49b414f854e24da0a6c9fd126d052e1f489368293135c49b4145891a24da041c083126d050e3748936827f195c49b413b881224da09bc38f126d04ce41c8936825f26e449b4129931224da092ca0f126d04764e589368237169c49b4119931e24da088c8ad126d043626d8936820b11c449b410188c624da07fc475126d03de3ca893681df18e449b40bb8c7624da05cc63f126d011e4128936807b18f449b402b926a042c44f87ad104a243405486f90c42163c49884490aa209f450788d9129203c4498835d0bea) (ReplayFast.packedGroup 6 0x60400f892b045e054a006c7eb000a0d84002892f00a2060410d800d05d20b8c27789330052005c497800d05d20b8c277800f045e24aa007c1671255003600b800f0e1e1c7c14c800502e2086c4998015001a25e400083d307aa0832006c0051266222449a814712de0b9c33781d1003a030c27b844b01d20094006802e804b24d4012861d021624aa012c181011a13bc14d89291022030c49981810ab208d43ac8889000a24cc0c0821b00a200a400281470302086c028866f0c8e1d1c27b81d10382095c22582ab039604fa00ec005125e060445782cb0592256404683cf005a24a40008811003a00140b88021003e14ec30f804f0bde0d0405e401d803a0ad42ac872f046a013c3dc803b05b5007600282af03020a6c0748097050e03d414580f9009e01542f78053046a054a00ac005125e0abc4998935002a006c010801f04de187c1eb811301f60b24016803112de24640848287067e096200ac00502e20abc4998935030200940028933126a0abc49780510302086c0198037005a2224277801908920074046806d053624a42a882b301d2204428e844b0c9a00f400a8271051603d4083840f00a500f61438587015e23e2012c2c9018626cc012800d005e25e4498800104ba034a01dc273020100c60028551024a25e418e402f800a000c4d980c3028e01440c0821b0cde191c3a384f703a207042258257055604fc04081c50636012400040298aa204940e44025800a24cc0288181043613bc00c801d00da0a6c2a882a501d100760028449126a060410d8051056a040c47581dd07720ec40ec8929046a029413980911022072c08087b9126100660028181043601444d389611261005e02389328023060400c400d8702204400b8928800f001c2f88933008e079c002807d00022224159821b03022264094855d05e219f40af80ca8013000453b804712f2012a003c001000a001c4a980510442002406589328013001403e8001031e079c49980470399001e003892d000a08841b080370002254c49980cb031e29dc2a8804702da0c6400280851255001e00280a7044200740008933031e254c0654001926624ac0008a7703020062000c0471112000443b816f01290006498800500520d7414c8007006224bc49580a90102011c0008889043605dc0c0822f0146025407981c5003a12542258603001224ac022817d0f220572004c29b08a60c2418280e108b6118419e893505da132a003c029008e154400687110e1a001c0b080ff0c4d001e000855101522cbc0188029001230fc62b80070fc22d0c5bd833b171e0094023801115221d7c4e686a7006a2eda006c0471112001401d88768013011c4448005007a00c44988001165e2d0c066892b015200a42a8805701a200245db838d152e0cec0088a91000a086c0208d050872315c4978b7b008e222464982990e221c3439180c1074a1d1c6538b8f089606040128013001a1d7c0e589351a221a1c4e789cd03c6018c1b9884b005d00f643b803b84360252004c551008e00d43534007926200045978b43019a24ac05480290aa2015c01880411a0a315c49780d1008e324c01e89f90d7e001c62b89f900762a5c205838d0b06012c5db400786c6001c51d867b001200d435340098676292c0c986ed152202a4636855116f6011c4448bb70012021c3688a250e8e2af4390818100d100f6000892b006200a402080a91a0a315c5bd80cd16862cbc19d8c93007a00a42a88047006a1a9a01ecbb7007a00441b18a910f66031452389f9128a00ea01ec931000224ac01880290aa224bc0548b7b019a2d0c0238b2f0676324c5db801115221ecc5238945000e01cc01f803c80af2dec19d8057008e222400285f102ae01843a1804b090e01741cc851b1579015e5db8011148e2a443d94007925600a40208057126224ac05484370aa200a40188c57125e2d0c023800111122cbc0028c930e7e1a9c0c7803504360f7c01f8bb7007a08bc04a8a2d10ee31b417a82f9149628ac390839309de004c006800680af1b144b8805e8083011c667814d02b605c4186816f02d6063c51e400980122edc01e403f8d4e1b6405d80ef01ee207201ec005043600440548b7b008e2e3c0128a03045e1dc404a8481144a02fc09a813102762af41bc85d4806b055c01e80b913ed00a6496892b006224bc0028291126200d4098802908de028452d400f8e3a003c0b24029925600d40678299061a011c444849512f604c44968031125e0014148821b12620dac040841f030200a43f2811d07be0d0402d80568053324c018892f125a17746208c5716860004597833b00222a4449580a916f600fc5c7875f019a1ecc01283c913f2285c00282911a0a24c401a8131083e01dc6678a5b0a9a329c1038abd00522edc5128363139a02744788d110fc225c40398a4d0e7e010202dc92f00b625f202bc005126224ac054808108a61544173844902a624d408580e6807f24ac01a80cf026224b4018892f000a0a440238931007e296c02b8207176d015e6498031125e24b42ee8c4118ae033449580a916f62d0c0008b2f0676004454887b3148e27e450b8931001200141488d05006a04c420f80cf05320c3410d836b00ee02040238889199e15346538abd005228941b1891f01161f8451d806b195e25c402f8947139e05d42e488b5115e))) (q (ReplayFast.packedGroup 4 0x1004085828d0002254c010801f04de24cc023888912f21db4015816d04521a1c2dd83730779005e0028181114e116c117821b042604c4088829100c61004085828d06c200044a98933008e22244bc800f12c200ac0b38153011e0bb4001804514e6003416d83810e8e09cc21380268017002c480893301b6005a005c9310002002c1bc88cc802f24d453b89530df2011c4bc896f01aa24d40038379006a05140f8892d0f5a03aa00ac015002e24044984017802a002c4948379119900560038001126624a449a815912f229dc37c804702da03540f88005126a010c14d826f12520de4495804d0802042c1d982e080170284005400f801e0012005c00502e2002c499892b001f08bc06784808017026c38b892f001624d4200892a80171c5c005870f12590036002829901861c8c457400b800a0d84499871f001a213c38e8023125e002c17482e309de0064497844905d224d40c0800f045e24aa007c559001e106a005c005126600344c5871f0e1e24bc14c80510302086c4448015000a24cc444884f001624bc116896112f2090c1208449048a193413380c3115e0b2c16489590072180c13d8247001e272404c885f079e149c4ee88a504e9005649880010102005407e84d5058a030c01984ef02e6072200ac00502e206041e8846c801f) (q (ReplayFast.packedGroup 3 0x24bc49580050bc60014054800112a6000c496888f126604dc02389790dae001c0a5802b0436060411780130222025410988a7001e059c4b08495026204d422d846113ee24d417682af02160a1c13880590c11001e00080350195000e00289350802042c146800112a6086c0c0822f0222005c00380030036008413782e31266002402389790df61be40b6853b0a0a1a3c342858503ad000e0028017001600540c0821b022208bc49a810b051a0d84000895312660024023888912f2284437d86f912c205b4347868502a6075c001803314e600340488381010602ac2c54017800a24d40c0821b0222229c22d801700c6) (ReplayFast.packedGroup 1 0xa24cc00180db0001001649585e30009000e0028181043624ac5008011012a000c000801113b6003c49940039266011c444887c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008000000000600000000000000400100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008000000000600000000000000400100840000008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008000000000600000000000000400100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 114, 173, 174, 215, 230, 235] 0x840008000000000600000000000000400100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
