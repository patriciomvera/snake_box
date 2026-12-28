import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762b45582b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c23827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2844f81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x11f80e)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219431845) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1da3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xce19431843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x111197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x11218f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4781f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x120810)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce1a433863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10a17b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e80c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b45588d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea39452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1141a1) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023fc78881)) (.fork (leaf 0x1b22644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c678af)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ea1b)) (.fork (leaf 0x13e2644b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcad8e240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744d81d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbbd702de)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xe619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3182b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4d897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca1a432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd55a3246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe61ac32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101df)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11518f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b43582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1161ef)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc7d8830e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb7d68236)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346584d)) (.fork (leaf 0xd619c32863) (leaf 0x128820))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c71867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbcd722e2)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe61ac31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1942a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11a804)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2844f88f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1181f7)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0xd219431825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5702e)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10e18d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x117197) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11d80a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11318f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x120890)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1a432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb956b236)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235464859)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844e899) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x114a27)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba1340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e88c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2781f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622b45582d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de37c6788f)) (.fork (leaf 0xca18c22825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6d05a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11b806)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0xea1cc32835) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1d239c728e3)) (.fork (leaf 0x1de2c45782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc05792f0)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021842f859) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xe61ac31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61bc3584b) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc3d802fe)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x112a23)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa25449815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be33c6388f)) (.fork (leaf 0xea19431845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6704e)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc33857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x1101a1) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346284d)) (.fork (leaf 0xd619431843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1141df)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbf57723a)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c62855)) (.fork (leaf 0xd219c32829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xca58d240)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc35863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b724c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e23c4580f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124898)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xf61bc3686b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de33c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10817b) (leaf 0x13b846))) (.fork (.fork (leaf 0x102151) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1131ed)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbd5732e4)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1822844e821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x123896)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ac05884950441111e521816d09f20b32201c3090805110612887770dae1b4221ec16d090510ee4f189c48873290c375873e886f0f8c1ef8220885f0f842a283d2885b077c521442594a627544f6841e8847215458c88588843278c4f383ac883f294c4e58b29138d106e49d893d0435102e431885d044510164fa8a5288070c1c10c4401824e04a411043f9885624e452643f390ae291a1f7c87511c90fae1ae836104410f1e78d8f2a85a70b4c6ac43c185a6355a1dcc2d31aa90ede1698d5287530b4c6a842a5854a31aa1d3c2a518d10e961528c66873f0a94632439d854a318a0b8c17118b90e6e0b88c5a872f05c462c439382e2315a1c8c17118a90aae1558c3e871f0aac61e438b855630ea1c1c2ab18710e061558c3686ff002c617437d85762f5a1bdc2bb17a90de615d8bd286e70aec5e8434d829a2ed2159c2b317490d2e1598ba2856b0ad45cb42cf856a2e52154cb87059e0aa45bc4345859e2dd21a1ca370c290c9651d85dc863328dc2e042e994720ba218ac8f914950c4e52588e1163e239217eca4b1202244c47242fb949e27d4403896685f328fc051840f02310bde18184ce85eb27d44e142f39496222c48988de85e3291c27b82e3069d0bbe35686af14bd0bb608e8a3e85cb35bc6b882d590120b9452342d39a9a00046a742cd83b6290a15cc33100920ce2158ca410e422ba438f42af975a2ebc04a42ab9866094461a417198a2314c0b7c16f0dda05c4527416f82de290a153cc41153a310a0d2cc6d18de065e0cb81a514821bec52142a598be09f463040cd8c7e033452242a3983e30745f88a9482e7301c0838c088017002c60c8c0718120a8400582ad057630640b98bc717ae2fa400582bb029a30640b98c1b17fe30045f88be517aa0b4c5e242a197b62a4c5ee41739812301c5de8a8b177d002e16a817305762f641568bcb05722eec1598bab054a0a8c15382ab055e0a840058f291e4e2cea005c00b16910a861508b56855f0abc5b042ab85562dba153c2a716fd0a8e1518b8e854b0ac45ce417385760ab40a682b3056a2fb45f78bdb17ba2f5c5e38bc9177a2efc5db8ba5172e0b3415482a516ee2de45b98b6702e62d92166cb8717022e0c08782cc85ab0aec156814d180630145f882d117d22f5c5e482d3976a2eb45418bae85a32fc45ed8a9117b90b3e1678b63044a2d92167c2a516cd0b363418a3e85772f341328bce855b053415c8bb8829b0aec16682ad05520a945c48b8b17062ddc5bc8b7316ce05345b242cd856a2e6215dc2b3174d0ae615c82b505622e6a15cc2b317510ad65c8800317250ace5cf823717410ac615182ad17190a8e15382a316f90a9e15582a716d90aae15782ab16bd0abe15782b11e4e3c9459c42b180162d1a157c2a116a90ab615182a916f50a8e15382a316d50a9e15582a716b90aae15582ad1e4a3c8c59b42ad80162d12155c2a116a50aa615182a516d10a8e15382a316b50a9e15382a91e463c8459a42a980162d0a153c2a116a10a961518b59054a0a9c78f8f1d16610a9e0058b3e854b0a845a642a385460a947908f1f16650a960058b4085472d3c150ca391695002e51a8b3c80130024573800a85170024572800a85130024571800a850f0024570800a850b002456b800a800f002455e800a800b0014537800684fb0014536800684cb0014535800680070014534800680030004533800284a300045328002846f00045318002844b00045308002844728ec51b8a5a844328e451a8a58843728dc51d8a56843328d451c8a54842f002c5198008841f288c00542059442002a100ca05001507fe4db800a83f724ac00541f98fce000a0fac7e5000507ce3f0800a83b31f7c00541d78de2001a0e7c6ef000d06fe3668002837718ac00341b78c4e001a0dac625000d06ce2fa8006836317cc00341af8be2001a0c1c5ef000d06062f6800682ff17ac003417d8bd2001a0bdc5e7000d05e62d6800282ef16ac00141758b4e000a0b9c5a5000505362d180028297001c2d080048293001c2cf8004828f001c2ce8004828b001c2cd8004827f001c2cc8004827b000c2cb80008277000c2ca8000825f000c2c98000825b000c2c880008257000c2c78000822f000c2c68000822300242c5800a8213160400441018afe002207fc57b001103f62b9800881f7156c00440f98aae002207bc2fd000903b617d800481cf0be400240e585ee0012071c2f50009037e179800481bb0bc400240db85de001206cc2ed00090356158800081930ab400040b7854a002205ac183000902ce0c08004816305f400240af82f60012056c179000902ae0bb8004815305d400240a782e60012049c14b000102160a38000810705140004081816e001203fc0b5000901f6059800480f702c40024077815e001203ac0ad000901ce055800480e302a4002406f81060002036c081000101ae03e800080d301ec000406780ee0012032c075000901360398004809301c4002403380de0012018c06d000900be0358004805b01a4002402b80ce0012014c0650009009e0188000804b00ac0004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a5408d45f5949623f42be88e1102a086a071c33101c60cca2ebc31111c1170e3b08207044616be00282208a0334cc14a8d3089f733fc66d8ce2898b370c4328dc4890f1f2c3ce437f8c961e721b3c7b10f3d0d5618888de869b140452389ab09f6293a042c33914e60cd2041c08501060b32168c2c907590aee02f85d7147d078e0f18a42855b276c4ea8a5e8557133456684c4854f2934164853d08c50a7e50c85c2852b0a54153829f0f9e290a153c7d3147d0a5614a8a44854b0d5452341a5890e293a0b9c5050be9057e11285ae82bb05740af8a4082e328fc1768a89024505361f083dd14b904166e183671b89002e15386ab054a05c41598c4f05560d340d2800b029a0ab415d8c2f183a30c45ed82d1020a2f7460f8baf0cad04165da8bc902e62f745ed8c1f183a2ef45df81050cee28fa0b9cbd7178a2f545f58bff02e630520d2c1a517ca0dfc1518bfa869b0dfc151834d17fe305c0058c308d57066c63c42a7991a322c3558c7b054e31f2355c2b318960e6c1d3838f833631da159c38f0d560de460b82b3069a3002355cc2d06f230446038c091856307c54b8c1c86f30acc5fe8bfb05a20ad61548be085670aa40d28be685530de435586ad05660ad434982a88d5b0abc5d946ab8c562f0a349c6ab0d2628fc5c085d717051aae52386ab0d2628fc5c185d517011aae5218b8300c62e02349cb8100be2e0a003cd3f000e3502345cd7d000a35fa342ca4b1b160c446c646838d0628fc72884151c9d1a0e72784111ca113b62768683149a3b044cc8ec289db290476084ed1d851a0e76084df1d8513862708eeb0bde3ba2270ca4d09c10df6785828b1e190dee78980091e290d360d28beb06fa18ac1568bc6834b0dec0d282af069906963158bc4833731b40cd8c6d034a29143808c6e83372904637819b14a10b966b882e5149e0b9c6b7467b9496115c10d881711bd195652184f90c6e10dc31fc16303d2078a31bca4303da0144216462b977a02945df4629983a307c35e86b70445189e6de8dd11ba6370c6e28db715a236b2312c371057a0ed20efc5b10cd5076e52181db0152077a30cc2230c2b09941104613884e0b04236461185ba0c3415b460d94a621fc2f5460b9496206425c46078b6e1c8a301c8870c0617ea302c36b06d208822ffc09b04410bde52884f705ed17e62f78a4c88ab291c1f5822100a611522fbc3cf01ba0f522fac2e3090517ce520819509ca07122f8c71d1481065e0cb8701148917be4f08a528bdb082c10682188bd30ce415c8a4d08d6118c07685e88bd7277449689cc8bd302c411045e78f7a0a0c52045dd81b608822ecca41031a1726520815503d20722030c4010442010c081405f80c2017c52145c5949a137421384628b83125424b82208187030c06282188b7f291c1aa835914f6104451f45ad90e221cc111431194a2206c1888a468b5728fc34d81b50d2d16a61f583328b4f253452645a591ca292a2d1c24d0441168635c86bb14bd167e4bc897512e625dc11186b30d6a297a2cecea512f63a9a2cdc8d311b2088a26fc4df14a1129e0ab84a68b330c4426545978e7e290a2caca51099a2b3c2634593949e0b6c24a848d1546121a2c8c27d092e055c10181848b1f243c48b8a5e80c301842ec8a4687f30fe4263425f99de097c678458d8d7e1b0452f458b8ed21dbc52f45879486291c28e84ff09ea0d3c0ed80db0152088222bc89508ad161652286fd0ef61e7a2c1c9f5088e293a2c0c813043515f652588930af915fe77885551de515f640988e08ae729143dc85728af7292c31b889511c115e652784f7099515de3dc879e8aeb233446582228ae7291437b862f0f9613422b7c53d0759159e55081e086a70d4c5234565995232f22b0ccef049e33c22afc91911d5157633d86850ce104860908a3e8ab713dc29c455989f214e228fca4b11fa147a2abca4303ca2a8c216455392d62c644b7454b947e0a5c09145498dfa151e36c86d08a7729442628adb099114e62628a508a6b3b541438ed68a4b292c47e85248a63384c1f28e148a5f3a9475389811306088a296c123147d047651f8a87023914ae4e38b11139914a66f38dfa850b39741428e5e8a373bd428d4527947e0a5c08e4525949618c440788e70a472ca425c4521948a18f450987a28a3f18f4509880f11c5147652384ff06a50a261448efe8a370a2477e451992ea25cc52f441192421044523451793e227b452f451592da293a139ca45156a09ca289c7b90c5e19b2288ca0f13e21f44512450f949e25a4597896c8a1b18b42fd450b948e13fc1aa45098ee21b42283ca4b0c7a284c472450387622b0c1d944f5948613fc21644f38e9a1d4452f44e99d4a126475344e19dd214fc77542899df20a2477d44d7949623f425c44d58efa1dec10d44bd912212f2268c7a116221e9a261c7b90c5e19aa25ec88f043507960f28a428973292c31884b59232238a259c73f160e1d02258c85f10c2297a16ac2d5149d12a64f789f314bd129e2338ac308d10956677825519e112860b684f903cd127e52388531636214224dc7b908a511de1398a4488e71224564848a88cb292c445891311d111663e587a088af224c10d4455948e0d5c563835286af0d5c523415f82be1b8c526445391fa18f43354451883a132a180c30506020862225ca4d08c6) (ReplayFast.packedGroup 6 0x178a310c9b3133d15b64fd86208a6b286c49244ed94361f5a20cca1b0d8d0f1e50c86c481af106406b436f8ada0dba0a1c56d02850aa615487a4859f0aa460682cf0a6a30921c0c2a907020f1c60744e189da13823d0c4ed0f411e6e3cd87a08ff33a8c75947f79d423aca3f9cea31d611fc67508eb08fdb39e474747eb9cf23a323f4ce3b07811f9e7088e268fcb383c71347e39c2238923f0ce0f1c491f7e6f38dfc8fbb36fc6ea47d59b8237523e9cdc11bad1f3e1d28da885a7345c16947c39a320b4a3decceb1a011eee6768d028f6f331466b400b801632da3d3c00b19691e96606838085531e941548be28f4b2f7c5fc437b9e060dea1d3cf0106f50e6e7818f06871f3c0478340c18182327a1a2c0c11939002e060800b19410ace1a28c8481831e941c783a7073603041598c4c8f4b0d1464447a3868a321a1bdcf0506f50a2677b828889c33b9c27047a19dca1382358cee30d611e7e77086b089db3afc276479b9d7a13b2315cebb0c551a0e75c862a886b3adc21a43c19c9a0f021dcce4b07710a1672482850d06395a142c2851cc91e4e6ee878f9b8e1a2e6d8868585ca366a1d2cd6b07490e7e6b4839e872f35941cb45019ac20e4a172c0070a021a146af82e51ae51a163458d808a031a146c742d39a5a0b4a1c1cd2907050dce6928372875334841a540078f160ea40038d1f0a0234d2003c0071a851e2e684878999e61e1e66e878399921af665d8693994e0e766498391833631fa1c0cc23059d066e29a819b073a0e446228c210701066e0cd8c708a6b302c1e3cbdf17e90abe5b982ae86fb2dc4157437b878e0dec1be8f1086f70dec78c43c7878e14d41be8f0e8a6b0dec78b44ed8a6a3b4c2768ec88a6b14d476e462b8c563b442768ec68c5714d476d4435886a3b3c2768ec4886b14d476c43c187821a0c72d43c1850a39a21dcc3b90d0639621dcc2851ccd0ede1db86831ca90ede1428e62874b0e941db82e51af50ede3458d88874b1a146cb439f873e0e941728d78874b1a2c6c3439f8d0a36521cbc397073e0b946bb439f8d1636121cbc6851b250e4e1c9839705ca35d21cbc68b1b050e4e3428d9085a70b4c1c985011a790e4e0038d4a87070f041c185011a750e0e0038d4886e70ee41b985011a710dce0038d4686970edc1a585011a6d0d2e0038d44868b0d141d280c118920e5a1a2c19b18e90b3e167839f07260e0c62342cf833631ca157c3730c560abc1a582cf068a1a4a215c435149e10ac4998a4c8c5b3b2c1a68ecc8bbb24dc36d87770da1105671f83ff1c8110462088415147d0ade00083390572177415b403f807600f401f86bc86ff29143e5837e8c230004308460394821d3c30345eb948a284c1bf45a1846e18b4301454784a2151a253ca4d092e129a2cfc5eb14a514464b989750b42167a21ec9f5149e27dc21e400980121442185c30306160bcc5234781852a1f523b7c20914891dae52989df126a27123b4cc1f183a1aa2155c2ab14a11d9e1ea8ac907ad048e51f804d005a048a3afc3d915120f4a3adc66d15ee19ca0e3ca4b11c22bfc47441c59482071454c81c6823b047409044d189a2291205cc2650171120e2418a4e8e8f1d1c52147238e4629023abc0010fd10a1e14389b88eab253c526475392d2293a3a8c971149d1d364b58a4e8e93259c527474592de293a3a1c851148d1d063d18a448e7f1e7c522473d80020ada30fc0a51476187a211c423148d1ce642d8a468e63214c523472f91d2292a395c8e114951c864718a4a88c7118c526471f844a00d20f0c1e114851c764738a4a85ff001417f446b88d62932230c4611499119e2338a4c88d311a45264485890a293a246c48d149d122e2458a4e89131224527418584fa06120eec1dd1485072e0e58a408e3707145204079800601e20e0c1c114811c660e38a408393072452044cd899a2942263c4c714a1132e2658a508993132452846d184a21b4238bc8df14950d461a88a46899f133c528471592a22932389c95314991c3638f8a408e031c6452046fb8e42290237ac71b14811bce4aa8a4c85170a2c50e435986b2291a1a7c34f148d1bc64e58a528ddf002451246ed9386294a374c7a514891b964a58a4c8dc7273452946d59392294a357c9c514a5046e08d8a3e8233046451f469d8d3a28fa2fdc2370bf51a5e34b8a3e8d3f1a7c51f46998d3228fa34dc7a71489162634d8a3e87171e8452243798f3a291215ac0090b1103061c580c1184e0a8c60e8c1f18521aa451f8c09181a2fdc15a8bdb019a2f72150cbdb17ba193c52540c18d5e0de46048c0705420de460386af01820ad45fc8bdf06e618ac157834b059e1a4c1a28b7114ea2dca150cbf117ee0a8415a40c197b603045ee45759c2615d470a46cf948a1e7c58587a28d9b29143dc85848387070c52046cb949623dc31e83128d830c3418782188d7f293c2a88a4f02da05ca35ec5131481059e521819f02ce0b3235dca4b11be2c742d243559496294426684cb142e0d5235cca4302c207a40f246b599461d4c65246b3885208622b1c0090ac61622250c067005e128208fc11f147d1a4e3498b8486f30de460844e189c23bba358c4e11dd91abe1bc8c12855f0abc5d8462b8c562f02356c1f10ec6290a355c04500ce0cca1b1cdc306c6371233bce131192385232bc295082a))) (q (q (ReplayFast.packedGroup 6 0xa1620a8284875318b43d142af91860ea2003c62d11860abc0038db8872f230c1cb439f91860e7a3e7c8c30f9d0d163168344938318b4159419b855e18b40cd40c18c5a0302172c62d11860abc1724793855e18b44618792873b18b4157839c86970abc31688c30696377a345c2af0c5a1a2a349c62d055e1a4a1c8c62d055e0e421b3c62d055e0d9a1c0c62d055e0e02151c62d055e0a8a3dbc00b0f6d0e4e31688c3055e0e4a3cdc37d0f3513861be84e08f430df43d0462b86fa18aa341c37d0d051fb64a887ec8fd725443f543b9882a0ee21e0c4151c7a0f024dfc9511ce926e64a88e768c6b18d431c821a910f243414541a19496191444a87168067070c01981c8833b06740d08218890f121c52241ab835606b410c479189962ab4267478d8ac233f23a7ca410c0616dc3a789b885cf1e443c6822285ab0b9c16a4885910a221c10d49bd89f205a416649b9960617c24dbc1dd1556079241aca41008e09fc41a46199b8618646e249b3948e174c4d48742935f024429e83aa9357307c3548c1c859f37ac29882ce933f15440b6824893373ab4757859d1d263a624ccc7c10de9265e157862d06ce15941c886b51921263648988ea92f30fac16c835892ef20544b8c8f30e5525be52884e5031a132a4b6c16d03c525ae522838b0dd2191c26a4969948e0d8c6e8496786c637324aac37d1d3e23e43fc87a10d062536144879f0a36253a406c80d1022086a3d3c97b094a293a005c62d0f4e25546478953129a002a4aac3450015254e46f8c7a92a32944735842b1cd918b6620815d18850df63168a50855f254415785bd06f92546520837d00960aba4a7cf0906f5253615980c092971ad463e493f949e0b8c49cc4f7090500e6520803909ba056c0e1417382e6293a499c98d1316088a452c8e1114a0882495c2db07be1d7a494c05700b628fc492c919148d1fbe3f785a680b3016401c871e8d3b1a740be869691631a942dc88b1009f2bd43364037806e013c38f4273948a068c14b82729247265c26f8a4c92430b7c39e491b807a1c7a1fac0f707ea0882259c4b31485242e5228279032a11da484c48309160b6c483c0b3044124161b2822089a7134c52e49019d3e1fe445b88f99d5a3abc2748e911d3123d61b5832e83fb328c0fe8ca488e7293c0b1849708e523b635a8c910d090b3e6f982a99c0e3872151c2a905460b3a22dc45b091523a6046882891cf3734472cda11b6d1d9665187651949238e752898d1d4d238604683e30a05237e65181f119490fb670983ed1c29229e52082211052010445348dd9d0a3a6246cca3f0146046246bcca30ec232922cdce130b36385246ac15b08d1234e10e821f0431234610982150431233e04b80b8919b328c3ac8ca48da71b4c36848cb8ba628fa464c6d10435231e0cb8a40918b382c71048c39ab60b2c6ae48b99d3a3ab21f8c3f1044122de3cd868305121e7c1c7851b074d22d66678ce28d671acc52848b38c0217ea458c5b90d4a19c22caca5109ba1652454c61d0bf520be27f85388bf31ee445445418a8217e2413c827105e1bca435c86d10d6297a3faca4d10ca1fd2457c4e5008e0cc2456c28d03c522ae3d888a98dee1ea2453ca410e362a6c0e548a5858e0f7c1da48a3831a156244ec707032a0de244dc37916121d0244cc5b302bd179e2f382750e81225e38287030435223e0c882189113029405186968aa7154c52748838dfe1bf410d48818b6a057a43ec33315820cda43dc6fd0a8d1fd652686f30e261fd436f822290ef23bc47d851890e71fbc3ab453f8a7e1b52438c5550dd921964bb89790445218e0d1818d1482065c2bb485f8856107452689df0d5d217614a82910e81216e52081ed008a071242cca850765159e52185670859215e29f86ae8d67131c55584ce8537109c359428d851a0a6c52e4855949a056c27582c9054e2b6423048538f921eb42684851857a1cf2427c03d0bdd210e160873c907f1f243d58740906f07a40f68436906b2904275815b1057070455381c2905307a40f682208bdf0b2427583308a7f17bc29f8a4c904b290402281ed0e312086520827f029e070a40ec03b034e1c7a40dc6430bf5204e49a89370435202e71085308a872914382865306f10bde26d8a51083a0bda249ca4f0926150c246480989b60c0c2654805949e15440b584828fff3a0474d47fb9d023a521dbce711c8a0eda3edce191c5d0e4e1c98e088faf37bc70447a59bde380a3cecdc91bbd1e4e0038db28f1f36746d945019b3a36e21d4c3a90a011e2e67a8d0a8f1333d4688439d873a337a3c3cccb19bd1e0e6658ce487230e4465e419b8336326a35ecc8119351a2e0cd8c948d0b320464a439387261e4c6f8439386961e3c6f0434b85ca1a2c6e542e5800e1a146da400785ca0d2c1c980071ac50b961728d9e86971a4c1a5878b1a451a4e34987891a191a4e349878719ed1a4e1ce878319c10e761ce86bd19990e761c88693197d0e461b3839d19550d9e0cd8391192d066e1c0819b19050c060d18a45031a06a41b38a40806b003c006822500b20c0401a46c78822248a30cc36b10d221bc1b486188b871d6410185c28d8b291438287cb0c8e1e72284c7031262094437586db0a1114364488601046e1de430e850c8a93094449b877b0a91188e3ed86228bcb24a42f245e39366) (ReplayFast.packedGroup 6 0x25947494477948a2ae423b46dd9496193c22b87168b9f387470f86771bfe1e92031ca410e961b7437d405f80c6017c51f45cd8b9e17341a74a919496222c48a8716950b290413a85d8944f0ecc54283b49373104454847bb8f76336c67345a7949a277c2d348ad86ee1aea3f6c8f310fe23aa0ddc66d037619aa3f5c4d114a50f8652183e107ba20dc45643c187821fb21cbc3c10fd50dce1b98396868b0d1465848c3818232ca3f6c9b90fd90e964dc8e8a850b0a1470c8e34873f0e7c46183a51b5526fe1cf8da68f8b0e7c6d24285850a26fa1dcce39077118ce0668633147d193e066864f147d0a0e1418a410f891936066864d147d24264848a4e8b0f289c2c34a79828a29e2530cb1114c12a26360821905362a22577c411081e2ba451f4a5794ae2942481c9031495016605e8058937b067c4de48a39146294241fc83f1489214e4298a44938b294c4ee892d138920264048a50903b0c2440e4921861a248215dc30708620aea103c88d040d09f6434860510de09f224cc4ad093118462138371058218424dbc9b714851e463c88a509137226c52246d18ee21b5c37e86d085ef0bdc5284343812a0d0a35ec3a90d792ba652588f70c6216922b4c56914a12b9e51f8097023d1b8e4fa86e295cb284c5074ae393c61b52219c43108660862570c7750d5d16c62d8866c95bf27745294add8482056c5204ad789b6131a490c43112412b5671b83b894f329e4526471f80b61c7a568c5bb0b7a0cc253cc8650dbe1d521f7c6db0da1032e52588f707dd031e06380cb0431048651f811f14f2048220ac4150fd524061e8890105c62b3e2ce8a4e8bab0d9c1c8856511be323a031c0630baa290a566c8f70b4914b651f811f14f614b2565ce1d159326fc7198284945f28bc5254987930e3a9a563cca30b163292561c1350d5228fa293ca3f00ba149a1e4c3c91bfd2af63378ae90ce124067098ef11bfe0f4470582e31c423a444804aa19542195a55dc4f9149d2ade1ff88f705920eaa467c01d003600542d188ce9337307c60e8135135628fa4a7ca4d1cf63a1474f87f90f360a244a7851b0f3e266c3414ab589d214bc52747db9b862b446e243b78fb60eda555ca5109ca2aaa556ca4b141e160640a85809557132c4b7870714852a8e73e8e84954301745214a639486068c5314a9d947e246434b4a779482072c53b81c8953729141bc8af90dd119063208bdd0546302460389ab017e2fc41c04a99947e0a4c08f40e781ce08821face1307ea38524cccce319f125a652085bb1331189e31389688c7f18fc521425f84be292a54bc919147d283652586411419119652582f315f6119212fc72f15f61c5a12ac25f04aa2972467c401119d168e12585a281bf120c06f848a952b00ec1984a93948a284c10d84d50ca20de226cca4b0c962a3a269c4d909a52a46523830305e125de52588f310fe25dc2be821a951f292c44589150d752a2e52382a5158a0d4a544c2dd06e2210a2cfc9f50b3d2a1e065871e92e3292c43f897095070af419d4a818ba21be637c85b102bd29fe47e85bb0cd929d6525887f11ee1caa197c3ff11fa0cba138cd0704e2341222cc45914890b9e67782e719e129ce52082790e350cce19a8abf066516a626d85a885a30ffc47b82d09463292c51885a4943f02ec05e8218893312642558a4f0442260450f46ab81c61aac1104a6f87fe1692536ce2114d73ab471b8e9d077229a64dc8e8894cf028c5194a65948206445104a6389fe0b323dac7b513260a2a530ca4b0afa1cac40a84d494b70b0c1104a59957e0ec252bc4ff101128c63958313082228c252aca4f09f2120a524ca4f09f2122a4bdc4a312f6293a51ec6530ca2086a51cc2c7145928de08c8a8f023528d6522865314451b960ae86e494670f5456283d294630c445134a2f902e240a516c3b515020eba2bbca45110615da511c12d022e288c5224a2b80ba1472514ca3f01460f52503ca43140e289e5238a4300aa13fc1a9806709e928960518a3e944329042728a2094471ec4441873e93f727ec52143e980060fa41104a21808e070a2d4c3030b51287e0018222943b293416485e89437292c1798913103219ea50cc313148d078652181e114f2078a507ca4b0c7a283647e872a940f01742c34a0587fa22ba501c19709952806014817093ff26a417d47ef949a086c40987ee93f701444fbc299059927ae3258a3e893716ec24d49e7925a27d44e749e58146046a4f0c5210c5a0a5421642ed85da01c408c46459b5a291c6e68dcf098a36643c742078c8a22a2101cca3194a080c103822090b3103c05183ce8c4b0dc415e88590c4927661648a4c93a70b2426d8330939b070c057871a9397292c40788fd0e41214616183388b13174c2c442bb86e20b84428406380c60aec52349c9949a136c15341939482056c01e81930385271e32386ff13871734440432f865e2b3419b490d921a0eaa4a8c091135e14f4486cad30759240e48c864b0e2d240671b87f107721e6c4dc82891d12253c74e851b1d5a1a0c3cf44598c96116245bca4302c607a40f0427d84fa088a3f4c903121a297a316ca450c7a284c367437d8c5a0df4480462d949a0df474f87f9133622da159c62d1922290c5208c7d11be0acc64c8cac8f470df445b4415882a1fa21dbc951082a0eda21ac37d0869)) (q (ReplayFast.packedGroup 6 0x2f0e3d98b5686af291c16b835d06ad1d666518ca5040609943ac47a394da1e8a0c9ca4104ea064a5e0c0050c512efe01e81c2977b37cc74285ff9c0e2b2a1ecc3d907aa0b5c2ff4bbb99c62d446d043739a1e0dca5dcc22107d60bfa5dbcbf1147e301c4d5839c976b2b545d9c7f114d23a745d8cead175f1a0c4a64bad948207b402481c491cf239c5c746938d260aba45cc8b90f452eae25584ad044124ce75289331d4d2ea614a8ab3014609225d3cdf51c0e14c470e4ba580ae02f440e4ba3813e086201ac03b00691e760518a368f271e4c1b1879c97431e3c3ce4b9f946e28fa5ceccef04ba33c25cdcdc3173321ac6e2446788ce29324b3cc8f12ce290a38ec9190e39060e0c1866e91cf36bc5238d9906c6239a5cbc8f70cd5259e345896682bf17440af462b8c5625325cac2091489259e2b2894b0199166e6d78a471b4636dc4b343e99c2638541f683e90b351d663ac876104450986677826119e12e4e13282228eb71d6c0258b8595d62e143374b918f261e725b0c97d12fe297a2d9c63b0b6619aa59ec86904452c4e60e899b16c20882574ca4f1d223a64589479f8f3e146a54fc631122a1c724cbc875122a2ba244cc54113ba118a2eac28304ea1cfa2bfc57f1679033654f80cd0ba90b4e44c857f05a5253e2bf894e86fb15fc1be49558afe2552461ca9f019a265a3d1c57f0f451e7644c879c800f2a7c06688c3000d1f7e44c87de8a532264294419b819a066a3c9c0cd153e1e4a1cec0cd153e0e72345c0cd0d151a4e0668a9f0d250e460668a9f07210d9e0668366854703341514565953e15923dbca9f0f6d002e54f800b198a33621c9c899153e03344618392851315fc144451b8afe146a5c7c8991bc52e3654f8cc297172a7c6604b89913237923a8c8070ea12e1e04b811a970b0ffc198434b851e04c457342e5953e226406682e50f3a2dd41a5494d8afe1e844a649338f4e09944994b838a8202444864b818aa229523c4c78906e52b8652989df15c12dfe208891507a12df636a8b2d15f52dee51f89190b1100ae015804d0aad2de603f806501cd2dde529887f15c52dd66d687db1b5d13ee67484fa945728ac523426b852a09ac3a04b7394a6150442b8b2f0da92bae3378aeb0ce5098e52986f10516145a130c26304c2088254fc21119711e3652884e50d6511ae66d8ce70f19119e2358a9f08cd2dc609c86c296df04e408d4b6d808a0d841994b6b94d23a725b4c8171032086a5b3c04b06612a561fe8a9495030ff4540488f8332223a2dec78b055d16a611080430b51012e2de804b148106ae52884db07fa274c01d821f03552d9616483389503010c19d44c78c76206454041ab853606ac2634a8d8f4a0eda1ebc3d7151a0f625b1ccef04b233c258dccc70ac2333c4cc495187fa25424fec1570e3127e6523840f00ba27e21c5c63d071527e652384ff06060d3a1c0c0cd147e301c4d5836685430e04066cbdb17ba0a840668a3e934f33446718b1a91ab1f146dd4773949a137446a47718f9a269c37746238ee21dcc10d438187020a8c4d58c0887171ee41c5420189ca13220dbc1b70402187c4fc862313f92d860188065066925461648950957b049c09a8abc96bf19c43378abd00960a0c0e14b5d85c6154442c4b5b87c602643b34b59948a1ecc3674b57948a1dd43674b559b8618146e24b5381460f3a5a8c37319f2343a13ecdc304fa37125a7c64f07fe0c4a5a6c37104312b4e5648e84879f2b4c1e744a7894e2bc2569cad307a12d2e1048a4496930b3c5644af1886e24ac1ea8099044105460a8846287070eb403d83b486e7230c1b942d391861eec67482d319fa1f3c68987dd070614a43e287e11b7610546e887f11bca2bc43d142af91860aba5a3c8c307051f0e46187c2968b230c16942e591860b923c9c8c30f250d2e461834a9687088421b82c307652d062a8809b07a52cfe26d8a50967b3a4452783a51d3a0df43fc8e850f4639f42ce8eac91d30ed41d882c311d12cee51f80a315312ce6522870306fd136626c8a4a966f294420e8b3589ba132a599cb290e39149652589190a492cc627f853a8c4f36f43134b2b86ee0c4a21dca5310fe10ea591ca531426222c3764b21949a056424b84688f4f25ec3d38220885710ac52845cb8b9618e23b6cca30eda329258ecdc310de371258dc56119f12c6640c85d10e852c5e527874916561d4a589cea91d56167473e87fa89333a947538983093124166e18dc5020a2412576ca4b14c21dec51e47238e462bb437d4b119496284c09581170ca6286a586ca4f127213dc583c0ad09192c1604a866a960702c423546978c3a1a5a467c08b119d24e649c8a4e8a8f24dc2a3450b948e0fac2854a55949e05b452a44d99426136253dc0970a590a96523835914f60a923bbc7770ef2086a2d6cdc30b5a371257fca470a0a01741a74afb86ee1bb2461cd1d0506346a060c8c301822ac464c40c1818232c2558cca3194a32445588c8e9133376c6ec837689333a9424c8ea68c7318e444c4af99026232257bc5410de12bd6048827f15e72acc1204059833201623aaca4d0eaa2c5438946479486063416646438c86191c10d4ad983de07ac52e4173949e05cc28282e315b21212578cdf71d5a382c74e8e2115aa29a255ccc7d0d7a29046568caf11be323c342474b9d22) (ReplayFast.packedGroup 6 0x318626a88708bf3292c37d820904222eca0f3c7cb0bf105660ac81e708c12c0e581846283cf02cc05681e698bf0d4c06d834e97671ee45d94c5d8c7a218a62dc2d510920d3a619c295186531664968a4e98af0844104857698ab293452989dd0df631542158a4b10fe08443574c55949a294c37d8211149621fc4e286be84c30d741304c538a521f823a8c18d1052079a37dca4b1426294a1b2c7b10dc21bea130c2d706b104165ef875106ca041413085bc98a30a640b34c4f8ae63242560c303158210ac6278a4d0591313e5258a5310fe284c4ee82110d5d31365298775142610ea625ca530eea31264f18c22958308446248a4b09fe1afc529887f138a293456082bf041a067c2654139947e2e1c09c4afd844a135234cc69f15fa1a62622c7b9188931265298a1314952926527816d1491311e0cf821900b6111a622c6350e7d07de0fb822081b3039406c8484988710442834ae394a61dd45714c4186e62ed66d086271b7a2d843e98e0b0fbe1f9c5da4c3f831a2cda53dc5290c4e36dc53d459f94a621e42cf4c3d96360dca058c0b1048130ee3dc862f09a130e614c8446966b063459a4c37832e14ea0cfc1a7033d30d605680b303c130ce0b78735059930c65b08900985f23b4616c95317c51e7651f805d05321e72615ceb50d0530a60b18a48930f261c75243c5878a0f0c1a74201831a0802311c7b10c461cfa4cccccf13320dca476c6bd17c623b458c4a7b97be23a2373ca3f024e29ea369c6e70da51e7651f840f0f3925f64be8ea4984f01541b08a8a833f067c10c4c258eea1ec460d4a17942e292a611c6d5165e1aba610ca3f024e2b9a60dc73f15fa1ba25f5c7b3176718f439f4b8d99f22d1a5bbcb790ecd14be0dd852e963b1f145c64a9d8b721a94336413982720882539c5b90cd928865298a1316ed0d361a68a50936737443ef436b9cf61f8420a8a4d1b42189c6db88e916c22f7c7058dc31b8a2c74710836b15aa24cc5d9491d8f1e2e3c47444c5898a3662482ca73148116b6520827f14410c1648282650b590976182825c91d339ec5b08e0b0fca105447448cb8eb20b923cbca471b5e0d8c5f5446d91962a721bdc4dd02b614f4236428985120dea2afca130abd1e563cb879506251a5e5238807123a26ca321c7cb0e06225c32186968c73174431c455f8c96157a60cce1d07711bce4c789730de5305e5d383b897ef26fc6dd48c9912e23222c6cc1f0b1a30723a8cdaf148e368c6db836317bd1c76318871c874f293c4fa8750871f0e3c1d34be9948a1dd43d9862c97c336645ef8b8f1b8637145fb878e979f2e2c1b94baf85461a125c6cdbb114f37445b047fb914e37ca270cbdf171e2c743c782e70b7910d67438e991d5e1a0c270828906f62f3c21a8ea91d5613a473d87fa85b70b6c3af4b8b998e333c3c18be8847b290413f823d14412e267068e208243028c0904b81812e2e7a2e1c5c3194523a66f98be091a30e944a78e9d09d23ab43fc8bae8f870ff4474401380260034468439f8f860e7a5a2cb45073d1f3e3e187ce87372d143e7428985120e6a1c7c289071d1f7e5c487de96fb2e246fc4b61971237da1a2c345171903060608b8c968f34545a34b19995e2e2a54fca9f149529e65c08a4e94772df452945cb8e0a172a4e3cb19148d051e0a38a78937324644dc40bd8856215a01ac0bd0069265e4cb8a4a84d7193413549bd9022271a3c5c9bd1485176e02f8a3b0bb50abe3c582ae91eb2d84753418b808a23d20c3c18b030e08625f0ce211c0e2f8260acb8707d5304e04780b88a331efc3d7851897ab2f54752497d92fa3a9a5dac4151c422ed25c3ca3f15862e1a608c29505260de23c4ccf90f110d2e1a58a3e981f336c4d3475382ee086a0ebc1d70ea522e63f888b8981b15943c14c0b9d0a25523c5c39d0ac21e2a28dc6830a350aa615483b894e30724538871885670acc5c54ab995722e2a602c50117bd2e3e6e78b8e914f36845f540f981fa03e452e45938b26229a16dc2db04411ac660f81391839146e270843505121ac41cd851b06f509a6134837897bb2f7451f4bf597ea0aba30acea51d4e14bc25684ab0c29300e31487590f250cd619a8a3e8f3b1e7451f4c0197e231f45208a3f180e26ac0664a37853204622d7c1d90f010cd60518299146d097601e833484b333bc67882e704ba09642d74bff95920e945d8ce9d12aa1fe47428e7d0b3a2ec25feccef19e2097412c83ea97f70e9474e4bf9809619aa192c05f06492fde4348369055e1d645facbd10f152fce6cc8a471b5e0d8c5d04bef919a186259ecdc31b8a2c7459e4183830619aa5f6c2d5079d1f6e63e8a411486324446f8bd88c8b2e3c3ed864497d736dc5ef4be98ac233e2169c56505a52f9e6898b4697cb3a943d38ea681cf00f42f6406780ce039a5f1ccad171521461ae885097c32b5470e8a691592253a2e1c5c319492f7e6e68b8e94e7011c5394bdd85320be25edca4b11e628f41894bd98d0a1592169ccd105a50c461888a4a85ff0d7417f4bd7956609225eacbab1d4d1e8e6e887e1171210546fb87f11c161e8a5e9c56519a10ba616a82e897a315943c343d9886e0f625e7c6b10a352f366d18db697971e1c2de4bc99b9a2e3c6f943659b860d946e2459b8b362e3a4e7c517139d2f1e01e81c4978b290413a818914ed)))) (q (q (ReplayFast.packedGroup 6 0x190c51f4c6b91160ddc63545f793ea17da56dcadb148d31b66368a50987330e45214b339666290a59acb3514a12b766438a42925f1ecc56e41fd925e07f2631c7b918c509861308a46987f13e461f4c25984a2912628cc511485079e31781e697672ecc5224c3b987629125f5cbeb148918e63828638840308045284c27984e291a38ec71d14951bce3798a4c886b10d428d49b1869a26c2593ca530de22c9c357452b8a56294a3b3c08d0ecd32266448a5098b7104462d46998d3228fa60dcc1b14890166187805887e30fc470948ed91da2ae2685c08f14b11b8e3718a529a13006400a81f69a07007c00d81f687a315441e84821808e2082680c2c307be289a67fc895116504860908a3e99f712c421149eb853227ac42e4c619426115c63045458a9e151456c472788d21c9c0e449cf855a273a67cca470962163c2114cf786b200bc1a745fd949a056c67b42038bfa080a67bc4eb054d33d652885391552133a415c82b14811fd6526892d13be1fd2679c4db0571308e26d8790960f37ac3d2455b94a6294461186af149e10ac2ad455994a6294461186af149e10ac2ac496792ce2c1a574cc2314a52a96164856e8d670c4459f86b28f1b0c443c646239106188a4a1c7b10c9a2d5a464ca4d0a7a29341608ae88e8b293c37588c912861d12315cea91dbe18aa244ca4f091a2a942444753837e1d4a676c08100e609220c2c24b03d2061266ec24d19b91ff620e82210b820b1c1bd43f19c2a0fb41f8449f948e1ff424f873110d20ce2675c18d1481241e3ba89df0de11c9e01989068e4b1c9c3924ce994821ee456886f499cb01542164ce194860a5c31b4cdf94821b5c4b44cdd811e0902490c2bd12413366272833299af078c01682cc999b30cc665caa703b921963d9866d0cde16e430488649993023c662c3e30761330e0b782cc9983104435d4c2f985e2ae2033c38300ce0ed23a7ca410f721bdc3a7406394821bdc0314cbf948a284c3ba8a350c4532f64ee8a70981f303c5254cbb86ee21fc5134c0f9426303a5b2ca1314952a8e51f840f0235010e1fe804316851bee26d8b648b3f3b7c37d83a50b3e2a8c4aa4cb9899e1e4465bca1714891f9e70687e7082a1fc43cd82890f3e1a0c7568e9d14d22b542988e20996b0dc415e83b2968f15043784a7b8016336c66a89a70f7611ac5a383730f9e1f146d087dd14f532ce2088720996329143178b5897b306543838a44960f323c5218a4118f61ad45ec4483960e120a458c8fd11610f4e16a880707a532be22381e3005a2422656c92d14992c5e52789a9162d29e653c837286df104448983d485d70dbc1754cab812a024424d4c29949e08842e08c289953387c5644ca794962da44814ca1948a292c32586bb0d2a226a64fc3ff062532760188029023502be05380af136d326e10385768d13291452587b9181e18b43448a46992f08841f582d90549296e1ff843714b20ed40478a5a992b1b3c3a082950b0d324e141862c991b290c0c684f9125618dc0b1ca43105208840b181e08b4f1b842d34c0f949621fc365407780ee303a645c1610ea1321e0f48c86991313fc181896e990f05840f143e194860f8421b4c858e0e132a641ca4d09ba05460a88a4c90030b5440083ce99030e0c2f44c7f949624640d08c6e98f3063444e8a42966b13fc59a4c7793be279a63ac9110a2d0f860b083e093cf222c4f349239246132a639ca450eea1ecc4f04c6f98de2912638ca451136179c2e44c6f912e0dfa5cccb9917bd31b627c896e91931bac4644ae9949a056c2e2451b9d223a1c74c8ae91d5e146a3f6c80f0fd92a863a086cf15412ffe5b08e0b1c421f8456a83c11be623a47038e1d17fd06760ce871e94b329641d74c0f810229646074c2f8752290c6488c99185d31ae00d8015013210dc1ea4c0f810201dc1d7476787c6026409380b885e3017c2e982f08d131a24521407f947e02643b3807f023529e615083a919322f8c60742e1949e0b842188a7898d33ab430dc6830c3529c65298a1310fe1aba51bc16104960924108885c9147228c52748f591ea3a924a6ca3f013a28da439ca711481200e528841d09f2133230dc7a1129a1e7c50b838e8407186c2fd41fd900621ca0fbcca3194a080c52086b5148607f40fb4c678f6614f40478add85061ee456e40ad816a02b41244c65814e02bc0f04c6394820a0c0ad81c28bef155405185f698ab0ddc0e34c4394a627d45914c3787aa10443a14039948209fc01c4b3383da01542b349fd948210dc41b89fc95b721844d183f29583292c59989ca957b18f452548d184122912397c3130e5e205c51e475b998e336c2b08bca8df73a4c4688a4e8b430c0c2d04689860616822fcc883184916865298c550df6292c43f85a1147e01742fc82990d12109c20e8429149e23dc3658c4317ba028c063811b042223dc3dc8a53053221fc61188630c5a161c55e88a08d131bec52985a1147e0174525887f18aa13fc10588f70d96310c1a784db14062f7416e80c704222eca2fcc64d0b4228fc02e8bdc8b43315427f85f9186e09bc10886fb1496192c44d85f918aa318c2158a5310fe1abc3ad8a530df6292c43f864b0bf21bf435d89770d1216823adcb0915b6109c560875b0bda016c01d881d066203a23adc8f70a0e19fc3ad88a098c717e462a819714ad) (q (ReplayFast.packedGroup 6 0x24cc45f869c81ab36646828561148a284c4458cdb020e32441a2810b15c2331c6698ce719fa2f9c3e2800b0f7a0e6c52182111886293c0b684f9164e27746f5864b122a16941ff8e93164627cc2aa89d113ae1504714820b041a100c76f8ab3148e36b45178dbb1d6a1f4c29480d50bda067c2778c07054630bc58d837305de36646d0862716c236dc60382a31d6a290c27c8d050646155414a83cd04910c8e44d8a410fb625bc61f875b08de39ec3c78ea5171e347a177ca55090a1074177889b052a09244b68cd701660fc41b583c914b50bbe73d8d0519b6301c1518c2f16360dcc6cc856119220d146638cd319ce33f45f387c51b42189c5b08db700161ef41cd8dbb0fa614a45218a4514821f6c272875b10b61e3c5c78df30fce261c49988bf0b8e0bbc34c40d589f229143258a1308620af421e8c6d01aa29041d680951935042e0838a43041608342018ab3148a192c5098211085624b4527855118da05b4520889b052a042c12441c387fe1cba085ca43149e05b427c82e10136067c6574107841608342018a45142608441bf86f714820c8c0838219021622bc15e410b84222914509820d0416041c10c83c31bfe1b1459c845706460dfc37b87070c961b3c1418d3b1a7a39ec7148c7d138203040058a4109ca3ad42018edf1a0a36645f88be90542331c55c8cd308d61eec5f387cf0f8a042c35782bd13ba04342a08deb0c4a337415c853105760f7c21b8be503ee3a445da8bcf18fa29042b287db0d0a1f2c44e8c71191d0436116822f1219042e4968a4f0575041e1e18dff04222914509820b041a1b1459c845706460dfc37b87070c961b3c1418d3b1a7a38a463e89c10182002c52084e51d6a1f2c2018edf156634146cc803d1a72070c1f68231198e334c3dd839b020e366463e89c10182002c6638cd30f760e6c1418a4109ca34e404d83ed1bfe39ec7148eb508ae3b7c2358be70f8a19a418985a5148e36bc20883630af236ec3ee8dd10d5e34343ef89dd0fc237ac20a83e31861041e5f882a1157211ac5f387c5020e24b42bc8e93148e36b43658dbb1bd61f4c2948cdb187a0daa083c09b07da290422b8edf0d5e34344ee8deb07c6304c354810d16f6041c085891a821b36646638c7d138203046698bf105422ae42358be70f8a002c3dd839b1bfe39ec5238daf06c636ec3ee8dd10a522d8447487e10f2e10546d0890106e604346008b8a878708445228a13041608343628b3908ae0c8c1bf86f70e0e192c36782831a76290427287cb080624542d283c3148a284c32586cf000231bc1038662878717b401e8d39038608bc2d289970cba33241e18a3b13ea22fc52782f10d4134f6522837f0dee2904272864b0d9e0a0c383815b0392070c019803d0432184452386cb0c4a14f430980b3086d34ee5208a4d177e17f2191ce29148a284c108837f0dee2904272864b0d9e0a0c3628b3908ae1c1c10683ff0626169448a8323148e29042728eb50416083420185791a7a056c69d81c29a7b37fc52383631b5e31f44e080c10016115c76f8a45142634141088d990d5e2b844ee8cc71bd6334c1fe85310f762fc41cd82a10fba2ae4294846b17ce1f146dd8dd111d21e5c6d0837319b62c6a191ca4d02b62efc0e1832308c614f269dc03d151115e6215892d0af134e6520803d16ce1aac38d4bbf9482139414d815b177d13be52181a700ae30e2248ca4f09de12442444b639bd614c45da4a078b021c82410c82114810a9600e801f148e0c0c1f582d909ee0a9248dc1990612246a240ce9109023a4a173ca4104ea20aa0ceca53125a2b82001c2e700062d8c11040f1940e291a075c0f101d62432062c0c50076067253eca4303c629f40f2407180e234de03e824897271d945c981f69a6b222c37149059482062448245758aea000c1f84d33948206342d64d2b9a56294a698c81315c134be20d8c429a5b18f45254d2b9026277c593453f80a205c2250c5550a7d01e626e8802808307b402881290082128403c45c589e213f452e44a78aa2107425342c1949a0b042e24d298622203c071c4e5008e038a693c5410de1349660f813918392bfe523840f05c62bfa4bcc9790441348e66d89a69a433484509820914893486690812b022e286a587c2110dd9169e2d38a4c8dc727d43718b0f0dd913865ef84e110d2370a690c65311a1347e6f987e69a3b2b2468dc5311c39304e04d8c129a332b0c05c4a11949618f450889171395345e52088830de926962d08a408873290c2e989a9087100264d280088fdb24643f64d15827a04bc0ae815b15f2293256ecb3908ad247e56e84368013247c004496d948613e44b64d1385aa201c1eb4d11809619ca687c309109d34364388c8788ae294a4b3c1c50042159a0abca4102ae07a44394037806e0862402ca4f05c62012461c2a112cd033646180cd14810f4617183d098cb006c00a8377086e28ca623c6cf0e7e1d04521829500ba0b340cb818f14812d9e520803d139919d62dd87b90ce92abe1818b66933b30d463284608e8b04ac3a24345868a328c06089c118fa31ec5578ca4828328fc35481408ad7294c5228a4b142615aa26fca4d09be2672067c633019d034631980d08633012c18c41398d5204e253ccc4714850676008819c87230e4453c4105820a291a397c72f149531166228a448c87) (ReplayFast.packedGroup 6 0x24a45238c9500360f62010cd991a0a290c15b83bf17ce1f142b08c91068a002c66d87bd0736084444d82951bd614f416484db041608342018edf13a60ae401084470b063a446ff8531121a08cc04783f117aa3102059c46102c202cc0f2422b948a284c1ff8c5d0aee225452b8a18834f37ac06a8a4d0a7a0b2426d810719220d140058a43041608342018edf0ac229143258a131a0a08446cc8a41106a06340ad88c910aa17f45f8885b08c217b45278e91177e0a84427803d188608ac1df8e2907fe08c46ff8cdb07e22f9c1fa81a70f7a0dcc5a287c5165636843cb86271b7a3ad43e9852917fd069e0d38a4109ca00f442d83c3086e08c652084e503d207120eece9d0fe631a2085c0b309090356085810719220d140058a43041608342018edf148a284c68282111b3203546ff81dd0bda067c15b8c2f19aa1eec1cd83bf17ce1f141b58d991a0a2914509864b020e290c0ee85ed056e0efc5f387c5041a067c06a8dff1c52042c1058403042214c41e480d50422291450982490b3a041c6488345148607742f682b7185e33546ff8e290216002c76f85611a0a366466d87bd073611ac5f387c504620b2473d83411d22091444a88931d6a2d8c1b98b1b134e17e43ed42459d2239ec7148edf1a0a29146cc8ae116360bba118c1dd0bda041c521805b09fe08445228a13041a067c06a820b0806192c11883231d22154453c89b9052a091444d8a4109ca00f445b825d06620fac6328a6e864736646828561020e32441a2800b041a290c0ee819f09fe17b402d8cdb0f7a0e6c2b3836301aa08445228a13049214c46f582b7185e37fc714810b0416100c76f8cc719a6339c67e8be70f8a1f542948b1b06e636843138323112628bc3cb8eb517fd0c8e2ce8e290422291450982490a6237ac1b187d50a5236646d0862714860adc76f8d05064604bc44a86ed0d5e27b44f889d71d6a2d8c5ff8e7b17be1e5c26d8949128e140448c872f03861d6c4788aaf109e33a43ed858b07050c8e52182b7148a192c50982111d6a36646d086271bd61f5429485311a0a2ffc5ef85010aee0c8a1e4ca471b5a246400483cd11360a543e48cdb1d6a0f2444a889318ad0f265228a13049237ac6cc8d0519220d140058a43056e30bc66a87bb073636b46dd87d30a52291c76f86ed0d5e2b8453789ed13ae2c6c1b98da10c4e36dc1e48e91088e25844b1805f00421cc44e9886b11d2370c5ef43cd8422291450982491bd636646828c91068a002c52182b7185e33543dd839b0c960efc5f387c51b761f4c29489190a6238a476f8a410fb6139401e8d23038a0dcc41b8da10c4e36dc1e1837715c229bc3ad884f1d6a24721b5ca4f1d26154427c816d08a2041c5218a4f1d2617b415b8225041a067c6ff820b08063b7c522864b1426341444a889306d621fc0838a43149e05b42a8817306810dae1b5837319b60f321b5c87f1bd636646828c91068a002c52182b7185e33543dd839b148a284c1df8be70f8a36846de87d30a5214c427c8e2906d511463578ae113ba37ac29883f106e636846de87d30a5211440b9834088a338a41b543f1985e336c58d43cd985e291458d89a70c461f6a1b5cdad148e366475a836b09b611421e4cd991b4236dc313836b17fe2e6437d43c3878620ac114822714b10f0e116822f14b10efe6488345185e33542354341841a041c52185ed06c614c46f582b7185e37fc7148c91068a082c2018edf148a192c5098d05042236642a882e314f20a54122889b079e29043ed84e5007a0ccc1a08daf1d6a29ea118c211148a284c124819d06ee2254449823087072c2438043238fb61d6a15bc2a30542301c5d28bf083bb03546ff8e29020e32441a2800b14863b7c2b08a450c96284c68282111b320004170859d049237ac29882bb06e23a4415b88950462331c66987bb0736336c6738cfd17ce1f1419184ff05ba184473d8eb5176a0dcc58d8c2f0546301c42c824714860a64623805d0f7207741668aa714810c8e5228a130c96041c52180d504220b84124800106e20af415b889504620aec7488dff1c523ad46f58d991a0a158464883450016336c3de839b198e334c6738cfd17ce1f146d68dbb0fa614a4298820b041a100c76f8211064628145208c568647336c6828bf10aee0a843ed8ab9134e1d6c1b98da30a021e3c3138b8f17fd08c6108822b046a08c4119830114b215dc520883714ed0ade06a8211148a284c0838a4305c2092415d8e91057a0dc42988deb0b3a37fc714810b19220d14005820b041a100c76f85610c9634146cc8ae110e2215c6638cdb19a61ef4673839b19fa2f9c3e282b705763a441b88dff1c52366416e88590c22301c73d82a3185e2c6c17742b7948e36b448c8dbb14de3ad43e98625070604341d68529044e02445f88c5d054230bc58d837306d62cfc309842710860adc1df85c9015a1ee4108885c85df0dcc75a8b62849321fc4e240d59c52042c0838a43041608342018a450c96284c1088d99111624545938b2318862b844ee8555149e3a4c6f580d506c6092416f843114a90926682856119b632441a28cc719a6339c67e8be70f8a002c3de839b0faa14a452184f91dbe083410582110bda067c53c84ef052a301c44d82a314821f6c55c8eb5187e2ccc4d3875b1cf60dcc6d185010c4e2f7c5b08df30fce))) (q (q (ReplayFast.packedGroup 6 0xc4500468994262e52338cbdf171e2dd43c7466994860174282889c8cb32944180882e8b9729142b985a1148515be044856e87070e0c38645b592c2258c39c437d9cf63a144a78a1706f9158e2bc8cbc82c7063400f801b002e13e40b1454d94a631345978a20834b293c0b284970349148e5278433127d013e0278670899329040968117132a16d468b4477983e30744cd86b704f9112e52682c909b61074581844b07d62a0220bca4300ba298a1fcc29309ee105c2a68562874728fc57380971a6d0d3e529887915c50b3666582cc866336bc52383630fb9077653481dc853b0a7415a4093812631f43dc88d084e72cd45264265831a10ac1fc84dd149a24b44514251902a172a049c8ed05422fc41518c071496294c0498a15142629445228273017e2904149890a8127024c528412586ee0f7c1eb4093824a0acc476809311a229041518c0714a60a845f88251148e016400085ec84a30a8c60382a117e21994334865904a2225c525821104120dfa128ca4b112a1df440d868d0b49075652284d518dd049e52382dd069d04963dc88d081930a845f882a3024a301a049c0930f722342049ca4b11da0a845f8866914a6148c52883110a4a246432c82a3180e27041418a410566011c04982a117e214940238a4b0cd2148c40c8311123219641518c070506294427280c914962fc413281f71a520ff2064c5c3024e11dc18983fd0d120ddc22b833103f209441d18966812713945f18c99191e0634415871b139a07544b784c90126285418983fd0d120ddc19886ab03f20e8c0648127143e040a23bca5105422fc41518c07050628545098a45017e065423b45239496148c38e434f861a0d3a4b3c103057a287a139c8ed05422fc41518c0713821ee452280bf04e625265218c8f0d6a21ba4a3c46b17cd24a62aa86ec8af723f42bd491d882224645cf4909886e342c11048c391861e1a311c623148524061158a5091d3246454548c799ee088245fca47100e26a44e34495949e0b6424a84888fab222c1bb8b5c8fa71f4c3ea8b751b7516262c48a3e8d0b0a8434240f381e605c245bc63d16b1227e52884e509950496093809902492276521816d13ed1e8e3e287dd1b7614a43d148878a222192437cc9917c51cf61518c090c610c1e183873c90bb24b4621484f8446102c43786fa9087277c2a88a4f125a189a406c55506ee28ea0f1ccd71212078a17fc01f00320bfa3edc2a3181214923e4c3fd0e011efe37b8707166e29022afc80f0abd1db60cc8b368ec730146f9475b99ce33f239bc8c317950c7e18f8d988e5f33840b14715994632943ae876314bd190e3218a4c8e0327745c146e586ee28ca1eec40707ba0f5a371c37714751a863b68b928d3b1efc50488868d2f1a5c52846998136319234bc4ff0606080234ac13b18c11a26525887f159919fe3f48a9c8c8f2db41ec42ff886e0b0c17f464382ba1b9459687148c4f1554378462382c207a453e4613902e1352236ca4b14262a4221cca3f122a290c3e58a470d2e11b42e98819102e18743218439043517e635a8a408bdf1b8c529418183021ce20b4ca4300ba290c0b485050599172652589130a3d171e02f816f0e6e298a2c5c01f003629040aa882917891596529877b188514e63908b250e55142652588fd140d04362158a531886284c445810c87df0fbc2848cc289c3155457b44c3886e296225ac54115d1122e5208883132a1b844b44051947e01445b7446f88ae283a228c99b0eca2f040fb43f587fa011c2f74263855a098a1e1c8f107850fc604a8ab6879b34445c243c9948607b467243c391fe236c4e743a194821bf466f438988361b8a1c2ca4b101e12d21b9cad714a10dae14a8291053217ac51f4341814a028c51f87cb0c9611b2191cb6912261d0a177c21b101a18e212eccf5118e14e2122c1a318ba2912115c4e506062db20fcc08d1989071e4498895148a220c65f402b852a290c028802b0f162e8c32b41a78a82277c4ec890c8287059424541419886293a086c85f149d02de18180b7148d041e6db80d597be13846e240d386062cc2001cb9d000503462fc8a44816f0c44481403f95562902010c02110fe0354526853d09b6041c5218ab3041a082c522864b1426084405b83ff07420e245378313082224545238c5d125e13fc2d0885b10ba2a244b38a41125207a401f40b78042035452682c909b6082c1068403148a284c10889d3009602dc215829b14e22a54427889f1142130c52040b7842217f45208688807f191c12383d880430354526853d0592136c0838a43041608342018a450c96284c1088021085617f44e48a41045a226c14a80b7020e290c06a8021085617f45208a4d148a192c5098211137603441ff803f0455034601080d50856272452682c9021902de05b842b148a192c50983ff0456224c01f40b78bd22a941d5837715d21b54527855502da33b201fc1f9038d00860d380d5149a0b240838a43148a192c10880210002109c4e4822b021900867148a451426192c10881a711360a5406a8a4d0592136c73e81071486082c1068403156617b40cf8225152a1b343dc84570dda3ad42aa802107fe29bc12282951486291432583ff07ee29bc1c28a310626104449486950cfe291c64a84f5007e1c7c60980b701a205040a180d2848b28c41898411122a) (ReplayFast.packedGroup 6 0x882139c42b125a09ca491c0310389241e10886ae920b028c559899e84d3084414a826885430a845f18b1915621a12166c2cd1485234e1e08ac90bdd2306606856116a1229656485751c39223651f8c0713561a2a42ecbe312a60a8a2f7c3a51762253a25ec4bd0bdd20ce15685170de1207e5e889530af5204651f829913c91fbe21882df1271122652784f709111f7e52386c115fd105e52382e313f10a5e5218297082d1f6e525858112d1077e31a87b903bd0d961b28a408fa718e423547c5925a294a3e1c68517a10a76209829c8f6b244c44688c08f5b292c489888d0e2d1e1e20886ba8f0713e43a8476f99b615843b6cce317191d164ec8a4e85470a8c5f18b1915622eba39eca0919322c644a48c7d175d09e63db82788be7169c31c87bb08d617ca2b1c56314a50fbe49883ee8e3f04f43a2419b9412066a37acdd316c11af66e98b7c8d37374c3ef46999ba22df234bc9bf0fa519d64df8dbc8cb31f143e94345868a334a320c34519a9002e1a2800a818303046694639818233522d3c0c10015033606687828af703343c34579819a3342150c2a10d790ea615083a885470a8c35e444b8606112a260c4c1096e0a6c012842c8a7325e45234389801a234a0a1c38914a502b652780ad0285122e6978a52889b04ac68a41c3942e070a1f0c6f70f8e1eb43d443bf92f629121d9c93d12cd04964458124874315ec525435f8eda2942196c85d14a50ca665e8a52863f222c34c42ff920e294a0d3c9e3034d034e0698a50856f27a43da42498492294a135cd3514a506de2aa81b682c7058c521426785ae0bfa0b9c5391495048e2158b0e81df30fc52840c9902218e201dc03b14a50316407898c8077234434d8d9912e200ec3ed8c91068a30bc4e38123073e2f9c1048d048077292c064842b14a225c45218a47060613fc01d8a470192292c4b88a430d3636640b9869b1b3225c45218a511496032452384ff0606284c3ba842b008e13940c686970ac62b841bb83fd184e0314224844d01dd031613389950b4e0244165890d06760ecc07e835f07c100ee5268429189a309c01d830314860dd454480c5056e0efa01dc3290eea10ac6268429084e0c0c5098a430f6200ec05e8893112a1e7418f80d080770b241fe8a4309fe0c0c1d688a5010e067c544803b00b609ac38f432984ce290218fc21f018a2a22135c26b03b505ce52087b10dc213244ca89df14261dd421586f115c21554449889508ae345c368883302de169c4ab895902e5099e4b88a4314a2063427289d1120a20dc11e87c281df02441d640c9949629444b88a430d3636643b78a4d0192099c51f80ef14821ec4370899506520c44411881f101e1bd42d38a47032e15e402e840f063e1472194c0ef0d3603243b78a4d1b32292c509863d11fa15ec2be848a81df099c4b88a430192292c5098c89148e03bc4b88a4b0d36290c0648d991912291c40782091496284c31e81c7141d03be51f897114a203bc4e8426792e21a6c5218a5101921dd45258a130c821dbc6cc83bf0e7a1dd4509864b06020c0c27f8c890cb2248c2658329065a024452087b1149a1b84264864b13be09b4133810311fa0e8435487ef0c0219d239eca470a490efe6488345185e271c68283bf0be519065258d9905461f6c39e8c07148e0c0418184ff00ba132c18f8a8a8193292c528897114861a6c6cc8a45034627fc61782a30fb619046038a47052e0c0c06449ff92e2341c6488345138e2d140918be68edf1dbc4b88a4314a227fc27c8a4f14961dd42a6895093ff292c4b8869b1b3227fc52287751426274450a8c2f05461cf46048c07038e328250ac97113fe34146488345138e2d140918be693ff29444b88c91068a290c34d8d9903460aac4048a470fb630bc4e389ff19220d143ed8c2f024527fe1cf8be704de341a4e8cc91068a0acc4e38d05168a048c5f3497184122fa45254947942a1a5a13cc7bb04f117ce5f38b4484f3251c5a2412399aa11aa077c69b1b3203bc4078a4a81df34b434d8d9912e2290413c84e5008e06544e685f30d36366414980bf0146292c09180a307fa0a4c05f88fd165632cc6108a9901de2d0a34dc69b18fa270406089d107360824682469b93fe03041a283a919220a8c6048209148a1ee437b87cb0c5e084434d49ff841227fa504c2a30751281e1268766940330240f349ff9a0a27441cd49f799b615843ad49d982da05ca042c2c50109274666d800b0ac21ef24e7c0c1138f002c66a87ba8193291c1518c071486017420780c90b0d2716200810287070e0c52049bb949e107424a452b8a8214aa4d3c5a119d5189e313855118b11c36386822093172b64439497b8e06121a4b4ca4b11fa18f429c47238e4629024b3c6eb13fd242e521829502de3332476c6f70e0e165452048a38dd61522417c4dd10e50f7e1ef8a38856b13f415a45cf8fae173a259c4b3148120ae51f805d17b91c4e4ac871285230a54148889a9037290c282816d0cd20a6402e8cca8fdb192c50987ec8be317c40ae84e708c51fd66ff82ce8dd31ba4580869a8f1f37ac3eb8d1a828f29344ef892d0fea088c58a8146830306043a147618b7606ea39ccea51d4e262c4bd8ca3194a3424350893314821d8446f8a428c8b1e5c3228bde8e3b09341f18c1283fb203c44981fc8e1b00bc032811c8d1b)) (q (ReplayFast.packedGroup 6 0x5bc748842d0202237c01983fd17e20fec1fb8d9907fe01142788a471b5a3ad412a8a5284e337ac6d78d9900162fc41d48c9917c619043dd868517a613ec3e78a4706c61f74294829500be338c5c688d5114e1f9c6f988e716a21e241388bb70d220be2145c83910761c8212aca170c7a0c4c648800b075232645f186410f7638a42988deb052a017c4ef89e7112a3b7c0e68dff0aaa336c23586b904aa1f3c09b883916d237142a485dd0fba31f43cc85290d0a34143f08bd317ce338c46a8b51114e36847058db71c422f7c56a87f511a501ae52882650e76366414a805f031a01144db842d0aae291c6d6816f05a60994019806b1426294a035ca5307fa0fec1ff805f052a1cec0228a470c7a0c4c44a818d0aae293c21684f109fa0d344db816f09ca1ae442181cd040a04dc4ef8a4f0c7a1ecc41e86b316d2143c22784490a9225044128719051610dc288806a85a7063427e84f11cf6294c527859d1d2200cc1fe8bf107f60fdc1ff88df0e76284c4ef89e71bfe3b7c31e8a130626225464883a919322f8c3208e290a6237ac005829500be1ae44218255026e20e45b48eb51b8a15242ee8c7d0f321a1468282d2826f12e43908a3f0146195c1b78437026e0532132ca510e760a5402f8265142e062421684b70bf909a625b85fc84cb2944526853d1d6a294c50980330c7a0ffc02f82950e7601145238313111637fc44a8dad031210b427884fd03ca05bc2ab8e91069a3b7c52684eb1cfa324400588df07fa2fc41d48c9917c619043dd8e2907f62afc1fb8d990a6237ac35c825504d20c4441c8b690d6609946e286d118fa1a1466d846b17a6338c3e78b8d0fba235429488a70fc2382c20a8e2115aa29a445c8ea50886209438c84370096124a134c73b052a284c0c4805f0d7200cc31e83ff148e0c4c44a8893149e293427584b90e4228fc20888470146204408c826d17d615dc0bb841b0e9215542fb8c6b124508e621b8492846b05ec33940338066284c52941cd94a624b417f418f8fb21e020c4c18f0311072e2a9874d05aa27e20c4c18917d5065652982ff0daa2254409411d926221ea022c18d09e900ce52880330f3218f439d829500be0114527811d031e294c0ce81c70d723404129823512110476272818f149a0b2451388370bfa056c552856f04720a6c01e81cc808b063c14a8446806708245f540319a0e09b4682402d91fa115c2af4029948201140148a4b0c9e2944018804d148200b42728033032a29140d48a3f014609a408d40c591160312018ca41039607045548a50805329040148031039607045548a50806300b4026811c805300a4018811c8073290410c888f007116263e585888b8329342e0894e83bf04ac09681de90b702e46478a43180e2fc44d5868b051d1c36176870c900b336c2b08bf48fd72294742478f94d238a456a4769975e1f2c604473d86c6229a2e7c561133115c67058a6d0c3515ae67185278ac22d420eece930d32382c29881dc89a7382c0eec7e31c42105456a81dc85b3331c46041ad85b22b220ccc1ad033229045298a45142606a41088bb2899f293c27b89ba828310ac20e814089270ed451683af012a0ffc3d9866a82af290426e8156892334c45294489933607da236c31108221c5a1fcc31107fe1caa1f8c26d0a4d0f9e3428bd10b7a36b45238ba108ee0b92062c8fd01890f6e6d1850086b7068c522434b8a32134216cc5cf0f1d0aae1ba8b4c853b0c4439040b5885624b41558abb14a102c605a80b0852715ec5e8899b0b8506a60cb81a914822f64521428f947e301c3b487ea84a729040c684e510b5090e75289891d4d06966ff8ba682672cf41b18a46826326cc040869a823f0a844a48c7c82230b8c2a8840f16a503e635a80d7975e2f42067cbd50fe61e6c144879f0d063ab474e8e910b82088416c8bb88173323c39e4085914e1bd4040cb751b6d01f6525864b08d901ee26d86fb06660ffc5fc406d84320a6c641406b809634441f8804e804f0d740424025804a009c527405391fa2a7a012ca53149e0b8c20e8489004a170427b805300d6292a029ca3f081e014c181836106b501ae1818a45149e15443a28a430f9613dc3df85eb0efa1dec0358a4f09ee154450982e3083a122401285c1034a192c6538cf7082233042d283ff07d621f40148a8a80d71dec527841d09ee201422b8225041a2a22012ca4f0aa21d1452184f7149600940358a450f96294c18187bf042217aa035ca4f004f107427b8303184500961818a3f1496293c01283f9148a18f452784f7147e00942a8829d0e8a290c1fc8a45142e00544dd85a304221b3c6334025949e15443a28a4b148613dc171841d09261244012802700f60f9c04084d31972133c3c880f9148a18f40354027804a28fc2078a4b0136293c2a88745148613dc171841d0926201449f849107b6136c65c84cf0f22132c52287bf0c7a01f40368027151101f605c807500fa04cc52e80fd00d502e65258a450c7a28fc207809b023e090c1498c6680d724bc10886ce804b28fc207809b149e1544171841d09ee0d2c0988253051e046c01283e307b602e403584db0222133c3c8856b0ae2035c04580ce8fd72f4c4a585788a7f04bc09d877d18890a4e14a82930fd504a651f81290a7d253e526841d08cd24e63dc8a4109ba318a491c8291246) (ReplayFast.packedGroup 6 0xa540518069149a136c1648541142605e4188863d0f66203c4208b6914de180445989d3034e2b4407a866b079a23c40ec817d036a0c942ef85e1078e15b4361861f00ea04342f44069948e176c27f840f14ae2a8c2f285e303b62a2c2c3842b021a1f644938b7900ea1bb41d5820514de1e0410b86c680cf28fc528863d14260c0439d805f1872293a015c02b0d1e00cc520820914a6284c31e81c70e2d00ae5288067015e09bc01540678e76017c0198a4114a6284c31e8301149a0824022ca5313be1b84509863d052a1ecc51181c7032a2ba424882050b06180445981b70f0900ae5288a53142600cc520863d0e760a5402f8beb1446071c015819d0922293c11b80da80571cec0198a53148218f40e38a1300be288c07480b3015e283439583ff0f66161436e8beb00da0b245288301052a00ac1ba80db149e2dcc4868045097e03cc14d404594a2136c164823b08c500ae1ff8a0d01d2294426d82c9052a00ac5b982d100d2020c25b84bf0982076c03386fa8057294426d8a3f052a293c20e8417057613e4265846508e60c24022807f005601a45a140db89b6107427c80451405020e64084630976020c20140b3852a2362057ca5109b601b41648a53142618f4180803314820a543d9805f1006293c057819d039a0ddc0e3855504da05c446c8cb307fe289c1dd80b308920dcc183821d0712100a059ca3f0146284c31e8a3701b502be5298a13052a017c070826d015e0ddc07488d8815f03841368a5109b60b2429e805f052a294c509863d060201b439d817111b232cc06d80af0165036e1ff83b5086e2de406d40e19cfa294426d8a53142618f418088031d22293c0698dad148e1cec648800b006631ec60482a30c821eec5d78eb51dbe01b42988deb14820a5402f8d05038e2dcc57489d513b6038459588fd11e238a423287171b3237fc107883b07362b1c6e28bd30fba13ec2948be70fc2235420a88a71c16388456a857f14d22b2445c87f51d4a3a9c5ef8981095636dc0018cdb17750386529863d038e29440698a470592284c07f8b4f0842025403480e109360404214829b080603ca080ca5109b608ec23140ff94a6284c07488d881e7008c4e940e98822097a06dc68d065d03566cc8c0918f629045ef80d51b86371423b839d06d221a4350406d8c7a294c5098a74806729440c680330e760a5402f8447149e1532022c78b080500ce31e873b052a1ecc02f803306ee294c509804501b601b41fe8a6f07fe0fe4208868f16561cac1ab8a3f148e05e441485db05da02642ef826d15420a7c5f58ac30cda05ec387831880db00cc5298a130e760a5402f806d14a1036e5298a1306ee18f439d805f11fa22b45078b2b0d1e083c1888815148e176c52884ff0bca178c1e287d9124e1b1c10b878080db0ddc1b8837500da294c1bb837510be1e2c2018c6c80db293c0ce8ae90a8201aa022c03314a6284c1ba8371030e0ddc31e873b052a017c2ab8a4f033a2ba42a0806d14a6284c31e88fd1656291c0228a5080db01b41ff8b2b148e0114528406d86e20dd4528806b949a0b24687806c806700cc06d806b00be0c444078a51148e13fc18e8a8a80d7294c39d803307fe01ac41b80db0c7a284c2be83a10f66017c14a87210d1e03a40f2863d14261c84107868f082205cc14a805f02020f5c46c85550aa20b54527826d17d605dc3a9841b064a1d343a485e503fe212c4da89b081b7294406d8a1314a5036e529803307fa2fc41fd83f71b3201ac41b8aa703de0ffc46f863d0e760a5402f8447149e3a442a280ff0202036c27e84ff148e36b475a8313102e225413482550ea609bc5f540db8c7a00cc1ff806b106e0fdc1fd8545020205e418880ff1dbe1cec14a8aa700be111c7488a4f1922002c46f83fd17e20ea464c8be30c821eec6cc8e290a6237ac48581890c7a00cc1ff806b106e0fdc1fd854502020c4407f873b052a2a9c02f8447149e0ff40f487b303d60a5402f873b02ce20dc2a2810106222a9c22381ef03d207b41458313108a25bc445842701e62b6408483d707aa026c05088290432036c08c41eb948e2a2c1f5809b146609cc6214189949a39ec2ce89df125a279c0ce8dff08ae336c23583ef0da21f3c3cc8c7d1a0a3ad45f386590a521f8420a87f10c363ab474e8a6915aa38847058137148e2a2c5fe8270826f0a2c4228dc51b5a2c7208cc03d19b104060b9872108221a3c51440ff80d600cc1fb83fb0a8a1cec14a8aa700be111c1fe8d99106e07ac0f781e903da0ffc31e87b301fe0c443c6810109fe17145238dad05160c4c40b888b112a03cc52682d30ea608245f541018622080207fc29502e61c8420882b507b204dc52340f3884e14cc26180950cde01ec33e8a3f0ebe036c1b682eb05d101ae0358a5081d303a4079406b80d600cc07f81011426294a080c63d00be1cec14a818d0aae011452389b702de10b41a683ff0312294a07fc0ff1426294a07fca4d14a6017c14a873b008a291c31e806b1396104401983ff070a28fc4078a0f09ba063421684f109fa26dc35c80a30202046429b80ff04da071c38d804b193a0c9c11c4101901e091c08041e582fa29ca0c4c9cb08220e14527805f125a0cd45088a4f13960adc42388870a29040614a86b9026d01ae528826500be1cec14a806b142e06242ab8a4f03ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1b42d08deb0a62294c76f8a130eea14840e386cd01e62ecc14a8eb515d206742a08a4d19b61f4c2f98be70006284c31e849b0c0217d2001cd9914ae1964215841d085224a429487e10042293452885a105920c0c26d8d991cfa14c45f883a9192232640fa84ff0c7a28fc604882b009a017420780a3133a0aac7148811079e008c20a82d713a604e41ff8b4f009e36bc38488d5194a000a026c4ff147e0174207829903b613d4408804d07b101b65f883a90b4e324464c81f50c721eec52884ff0c7a1ecc6828dff148231f446f818d0d0a2f4c27d8be7073e294c76f8a130eea14842a68295005637ac1e485311d6a336c07a86230d2e10dc29487e1028e294c3ba854d1a0a2fc41d48c91193207d452088df18fa1a1407a8a51031a13fc3d98521052a0f24311843714263b7c31e84dd05b620fc036819d10860ddc1ec831f158a08841638a57088a2ee2036ce290fa214c46ff8deb17e20ea46488c9903ea18e43428bd309f62f9c2d387bb073e1a5c29487e1086e3ad43ba8a130c7a1ecc5288e7d082a295c18182c90856107415a8e91019e38a4292806d1b5e0bfa067cd990202382c7108ad514d2033c74e801d0ff2186c7568ea512fa10fc156890885b7294c3ba8a511482063427f87b30a420a541e48623086e341446f8bf10752324464c81f518fa1a1407a8cdb142618f451f8c0900ba103c6238c390146204474882db1cfa067442186e485b738a452987750a9a14c46ff8deb17e20ea464c81f50c72237c3428bd309f62f9c2d387bb073e1a5c29487e1086e3ad45098edf082a0b2416d80a3081e017452987750a9a284c31e8a5111fa0be42aa8a33079e0ddc16b8a0f0272208c02742db9b3236840808e0b1c422b5453485ef019e2b244cd82cf055e14043224147949a39ec2ce819d10860ddc1ec831f14ce28cc2088e2916aa088451f8c07014a105400289ab055e1a7c6d186a30d4a01d40a38e0b1b32388416d42ff8fe204242b842f982de294c3ba818d14ae0b24215847f1a4e0be457d882309250be6181805d09fe1cac390837718b61d241da884d063a28aa175ca4b122223bc39042db9cf637fc56a8a6906fa1fcc564861b059e3ab45ef8e9d0a023a441578b5d180d096e6ff880b0102382a12bcdff0fc214c2040c69901021af207dc0fb04ae096c16d42e9930e090c52f42d38d2e0b4429484d284ab302412a42d19b5a291c5fb821c856f026c1f18a32855b292c1bb825f056e0ab41e189110b490ade12f8c5511e20ab215ac6a30c120f3214fca4707a630da145c42307e610445f64271889e116a134cbdf059d0996282805d081e2d6c495882918e6103c5ad872e84bf0ddc357425588ee1a4a127cda31b6e1912099c1331741051656a8a6912aa0b3c569413f99e2093c677401f803e00745aa4133827e0514099414b8292052c099423f802a005c5aa423b94a2294c4ef877514260c04357876b126e28f211cca4f14a61b5442f855501bd08d652988911a55087645384c50201085e4418af902de2f5a107ca530eea067442f86be840b293c20e88e10b2508065298a4b0eea02d419441ff9496284c0e386ba83eb30b415041a5834a2b220f5cdeb0a622a320f4c8fb056d03fe07f8ce283cb11744c541d7949619443d640d7948231ec3b280d6839f292c50984570e5506de52889a50b2a10ac62641b5981a149a0d5c6711be5065664c885c831f073c0eb41898eea294a07accdb01e903fe2bc895317a5019e1508cdb01fe019a0c3c7d30be62f9c3d1417f8a0608fc1da417d8eea284c63b417b991608820bbc951176d05ce5e9876e80570844015406799c6149a001ca4706c63a445278dff1bd6229c7058e2115aa29a42f78e9d15921fe43fa861b11ce3ab47528ea71302260c255862900062d446718bd300ce1a2a057c0af10c905c65ef86bc82cf2f7c5de41378c7a284c06240af83b202ba08cc64d04da1cfa084cbf70e7904066d0807481ff2f4c228857881eb2f4c2b540f394260912075cbd318190386280867081b7333c3b640b382fa08d2057c97312ea14443f482b6810b293c2a8874481070634528407f90ce0a1a015c02b149501d633a808480db3a94753897d156a25fc33f406994a62214625404594d6186a019c30101e100ae529802b0c7a01143438cff006629041048a510c7a284c3d985850b020082033c95117e10116033854d0a6237ac76f873b1922002c0198c7b18120a8c32087bb175e28fc528863d14260c0401581791382290414a87b300be01143cc806903ea225444588db08ae09b420d8dff0dae1b4c22081710fa605bc2e380a3187226dc5238dad1d22013440788391b3237143e787dd0a521f84137806d00fe29344218bd680d30114033854d142629440158179062200cc520863d0e760a543d9805f15d206742a08a4d0592136c1368171016610443c38a6f13a6069c56880eb012a01d433985e903b205f421583250dda1794034407f84b2203c6cc89c105461f4c66d8e290a6237ac5098eb514a20c4431e84db05921acc21381ab17e2185403f8ce3171a04dc7058e2115aa0f0445c8a691cfa210c5eb407f85462f4c2bc8d0317822c4a036c17f1482220c3034069840a063a022c033148218f40e3805f0e7629445098301008a2934164806715d215043d985850a9a28fc01581790622) (q (ReplayFast.packedGroup 6 0x1b3475a8ae9033a15044ed89d5149a051c26d82c902ee025402285311bfe37ac5f883a90b4e324464c81f50c721eec5238a13149a051c6cc839b0fa62f9c32c85290fc20b2452884db1cfa36b431e87b31c521054027863d142629443ba80f3149a051c18983ff0592136c6cc8deb052a1ecc6ff870f00d6343c339849303b21a0432a8e9100ce0c445b48c81046e0a6a033c31311e238a40518e7d17e20ea46488c9903ea14c438b80e9122e01445cd88f5086e061c58184b71339013e0338681016e0f32022ca3f1232002441f80b700f60f344358679084633fc5b4402397e20ea45298be9192232640fa86390eea15342988deb0f661484015829514262fac76f80031b5a291c6828dff148231f44e888df0d0a2f4c27d8be719b603d434b82d10a52382c3f08e21015e294c3ba854d0a6237fc0018deb1a0a2fc41d48be9192232640fa86391482237c63e868517a613ec5f380f505a2382c7108a1313a21a5c29487e10f661484015829514a203cc76f8dad148e008c04a860900da294c3ba87b30a4200ac5098beb0006291c31e88fd101e01140ba804f03b201dc0e6884303d227c44f684b1013101de5298003148e203c50980d514a61dd42a68d0517e20ea45f48c91193207d431c8a4111be31f43428bd309f62f9c50989d101ea000c73e87b30a42011475a88fd0c7a2fac0ba804f148e2cac40780230c12025414a8a511dbe028c659868100a2033c748807681ab135c51f406d9b3236846db80d5039a0674421837702720b3c75a83b9078238a456485ef1d2203bc27c863f12c2258c1888107014618dc03684c2820f2a5c3a140d594821dd45098a470c7a29446ff8e7d00d60e5c09c82cf077229a471481ec815f293473d81cd033a0e5c4f889ed1d6a03543ba8a13149a210c4ef892d148e18f43d988fd101e07a405787550dbe1b6c22b81750376013c20581d9013103566cc8da101aa34146488685075232640fa88df01ea14c46ff8deb0c722f4c27d8be71cf629342ce8e2905a6241474840d5976e041c16783b914d20df47148ac880cf2fc463d868519b636642988deb1b5a291c6ff8c0900ce0b446d08e0b1b6e388406a814482ef327c0d34147901e283a09ccbdf047e09f400d853d0985026667c842313422464512828a808b18f40018a4714a61dd450988fd1656203c011860114821ecc290802b052a2fac52880f317d2106c2128099039a067442181e913e2115c05781bf0272028c6598c6b07aa0f3c64682d50a1e0d340224139947e246441f8cfa8133294c0018a47101e284c09c8a530eea15342988dff1bd634145f883a917d2324464c81f50c72290446f8c7d0d0a2f4c27d8be71426274407a86970a521f8400182d11c16388473e8397004618f452388fd1656203c3048cdb1dbe36b45288cb31c5212e456a8c0914d23ad44aa8e8515920b3c12782af13361ac424c80cf013104e626b8a3e808b18dc48f4023828e294c3ba87b314261534528863d0046067442183770a7a094c02280a3146e08cc2614045804228fa011cd0517e2294c5f48c9118fa1a141d48c9903ea290446f80f5028e36646d087750a9a14c46ff80031bd618e45e984fb17ce0b447058e211426274434b85290fc2336c76f8dad148e39f41cb817714a218f40018a4714a6284c3ba8a41028e01ac0118a5300422942011cc091cfa294c3ba854d028e0b246cc8a51148213746828bf117d2324463e8685075232640fa88df01ea18e45e984fb17ce27446f580f31dbe000c31e8dff02720c440778eb51d22008c1ff817f057238a402283e317a904e652987750a9a14c46ff8deb1a0a2fc41d48be9192232640fa86391482237c63e868517a613ec5f38a1313a203d434b85290fc2000c1688e0b1c4239f41cb8dad028e36646d08db705921ecc290829514a203cc76f813907fe05fc1f186551d2238a456a8eb5008a17bc0c58bd48273294c3ba854d0a6237fc6f58d0517e20ea45f48c91193207d431c8a4111be31f43428bd309f62f9c4e880f50d2e14a43f0800305a2382c7108e7d072e18f43d981830cde1e3c09c417782ee041c16783b914d238a40f6cac91d6a302a035c37706ea0dc45958b7307fe01aa011ca511482137429887b31bfe060c714802305a5062e564823f04d1051e5288a4109ba294c3ba854d0a6237fc0018deb1a0a2fc41d48be9192232640fa863911be31f43428bd309f62f9c07a82d11c16388450989d10d2e14a43f087b30a4200ac14a80f3148e18f447e880f0b66114c57581831656012c0ec8147148e203c47e8a530eea284c3d98919005a00243538423127a21844168262828f28fc0518cb300a227f41ea81471c522b520a3c843078239f4534813994a2290452987750f66148414a8a131dbe18f434080a31966014406786151d221fcc74e8ead1d6a186a022ceb50a6237ac68283a9192232640fa86391482237c63e868517a613ec5f386590a521f8473e8dad148e011416984770721011675a8e7d0a6237ac46a88a71c1638841cb87f11c520112067ca4d09ba129a04cce9105a501de714863d148e284c47e8b2b0a6237ac6ff82d3093214f41f1809900ee3462036c4e505160a7c1ca8399031610da011ca410c2a2ad40f681bb00960712001c00317d2294a001ca510c7a2fc41d487b31a0a37fc6488c9903ea) (ReplayFast.packedGroup 6 0x8ec0b685510532292449b8a3d04720c2c63684cb1482139c05780ad11561bdc04c40af99da233a056c9fb186a088204cc72906c902165258a3f0c96000c529877513be284c445830b06021564137802080f316f43b140778006292c0be8a5280d3302409f83e680cf0ff45a1405f948e1cc458f83f2809f015c48d404589e20532001c209000500ee526815b0a7a118a019cbdf04aa1912001ca5114a61dd4019803b1496284c001885f112a224c0688023147d000e529803b1496294402782e1006605b42a884f90006011402f820d033d017e51f80a301be1dd43d88a1313d602b402f8129128627ea02fc4010e3a0882022c04f0d7e291c5298a4b0076294448c864b03fe008201dca530076284c525403b9496294c52880450042000c529807713be2944520818d0066154451f805f016a08044838377125600ea02fca5317d229445298a3f053229040c6803302da154427c800302c618dc0f081ef00be0ddc43f83fd191a1d9c57881f901f6102420980fd00f1017e528803309f2290451f81630006294c3ba807713be013c170816d15c21dac42f8239126e31b42008a3d08da04841058a1e808b294c03b8a51009e00cc3ba8003008a01a402f8895112631bc033837713be29040c6816d0aa213e417186bf16660adc1ee848508561e9c3aa815d0db6115c1128523014228cc21783cf106e10dc2068873093a138c03c4067948e149202fc64b0066294410789250d750116001879d148e2904529803314a201141bb8be90aa228fc0518299031a19541b7851e808b294c03b80030f3a291c04285311bfe341463e89c118120a8c31c8a4111be1dd40228bd309f62f9c2d387bb073e37ac76f880f147e028c14c8e2900ce29440c6804f1d2600cc0b6855109f22b843b5885f126e3ad452a8a3d05aa1aec48e805f01322b6c5ab81d30f56163c12180f505a639ec138882e8133154432a88cf03c502163ba887f06521dac49b8bda80f306341468ad912d901de5268835000501a60428a471232192c27c841d08e61544520818d02da203c3f680cf115a1c5c10288e111260a0c63f89eb03c5013e529804f1426292a027ca5300d2013c03b892d1496309437f86fd08ae2b8203bca3f01460a640348a53009e292c03c406994a6292c52880690042294c5258a130eea01a4325883f009e07344f8892d084a00cc0338077009e00cc5298a4b142629440e68961033a225444980670eea01a4637864b107e09244ad8377125a29040c689df0aa2000c06a875502ba1b6c2c082eb0a2e263c272882710e607c41434077948e246440784b10b6901a60198023147d013e526800312a2294c3ba8a4b0a9900ce52980331426292a019c07714a600cc5278c250dfa1bfc027819d08ae292a027c04f00062544526404f8066294c03b8c250dfe1bf452780688067294c0198a13149500ce5298a51006601dc0108a4a80772904023818d047a094c04c40338066291c03b8a530a4900ce525810700ce294c3ba807714a2000c05780e9107e277c527892d04be189c76f841f033a27c444a889318de03547148eb50066203c1c282eb10621bcc419403394a2000c0838a5313be1dd4527892d015e097c31380d51cf632446828077009e31f44e0863908d62f9c15b80e9060614c46f5859d1482237c01d8e911bfe36bc19885290fc210543f8861b1d5a3a745348ad51c42382c08480f5175e301c14c840f006502be5278a53015e292a083c003106a2932074c64b1495035652084dd031a055c27f82b7166608841ec83df081a101c299853703c9033e1ff8384815f1dd42a64077949601dc51f80a30532293c5298079149a000c5298775149e15344a8407994261dd451a88430dc2067444a8893042d01de5258a4114a6284c3ba8077149e24b44ef8a51031a000c12f804707fa01e411e82531a020266118890880f3284c1244077949a20d4001406d9b322392022cc09175e18f4022406b930e090c2c74067941607a2027ccb1056501165ac8c908007000c525402385322412001ca510c7a000c527802314a6284c3ba81c70d9a28d442f804514a61dd40018a4f0f66148414a8904808b28fc35f8a47005a0082011ca510046294c022800314a6293c3ba87b30a420a544824045804228fa011c0231426294a011c023148e203c0278023148e203c5208a5317d229440c68003149e13e43ba87b30a420a5431f8045149a23f431e86371966283c1bb884315e1013e26b8a3e8047294c0018023101e013c26b8a3e8047000c5208edf14a61dd43d98521052a2fa4528818d149e13e41e48d0517e20ea463e82a10c72237c648868517a613ec5f3863f13a2011473d8a4d11fa18f46ff8daf0662019c0b4802280cf28fc60389ab11620e4466d893317ee154410782af063e368c2cd8e2916aa04c475a81dc809f203c52087750f66148414a8be914a2063452784f9079218fc31e840f188e283c1bb826516b611d41338220808b2944520818d0006293c0278a510006293c27c841d08e623f4520818d0c7a1ecc52987750a422fa414a8045148e203c5078ac109ae0ddc2088a3f16b618dc3fe404f942e01e2022c02514a1008e207805d05c613e457f83510fbe0a742eb809f15420ddc5bb40038c7a1ecc6828a510006291c5298edf14261dd42908be90a9a2fac0158023038e))) (q (q (ReplayFast.packedGroup 6 0x333c6718b511b4236dc5238c8f14862f7c5f084770d1501a66478bf119b634146638a430d6a15cc034428d9b5a36646d08db70ac2336c5238cc7049e2f842fc880485173a1c0ee81f109d2167473d8e93047e10d2142c92d05e909f62b08cdb198e2fc440285bd029323342bd8293029218a2138c7b90dee16ec4ca8a9b188a152436c872483d32b2c0f48bfb1cf608e40f642699d0e07720f4ce8503ba08fc02081e884cb20145d042638a4a366212acc8f04aa340c1f342559b5a291c6478a4317422fbc1f34243841229120d9c1b30ce50106756859d008107c60f081f0836b149c0da894b019908fe0e987f70b3a3a4a11ec6290af508e62748ace842f0324237418984220622107c20502e900a60148af0831306245294201841a2efa0f2c4db0326004c14d41d78c7a293426d85c90282222c18582fd0bd106de31e85c911160c2c17e8cf2831329445268a4309b606dc2fe88c90312075c52187b91496082431641d794960834447829b177e064c64941b7948629040db87b91496082431641b7841229120c4c2091489055e2988232823f0ea408f41219d5a3a1474c80ae82133a641448eaf03c902be0e9862a80fb37fc29887e100f902360bf8238810f0e4c565407782120a82039cbd10912207a037c649138501067498a4f1d5a3abc7528ea711c63a6425287ea804f009c00180411496192c528887500ee29345298c4d14261dd42158c4b0602293c26d80b709f2132a020ca511496000c013887500ee293451f806f148e269c2d084ff00ba06dc5208a1714a63134625834f0856293c2aa843d166a010414c84cf18520d1c5c0406f9496000c013887500de294c5098c4a80df000c03b8a4b004e294451f8a4f149a10745298a1309f2136c3ba806f13c615440b6887502ae0d3c21e8a49092e1004039407d882a083a037ca4b0006244c528802710ea193c180806e80e70f2c0904027949601dc5268003004e29440a08188804f009c5208077149a000c039808714a2063426e84ff0b3201f452940878f3a01ce03b8a4d1496009c5208a47010e01cc0018a531426222c69081d6810f0c4440783f480e701dc5268a4f00e6107452840739496000c03989150c96293c0138a4100ee2934529888b14a213e40c684dd06a901ce5278077149a01cc20e8a5080e71e745298a4f148e294452580031116244c27c80271482063403b8a4d09ba18f41aa406f8c9e0d52013ca4b00ee29340018a530eea009c0a08a50804f292c0138a530eea284c3d88077149a2944100806f09fe2022037c00314a601bc4fa8a4b004e2454325888b142601dc5268a4707fa201c6908087028618743da88ad042d01be5278077149a01bc20e8a5080df294c0138077149a294459f8a4f09f21ec43ba8a4b1426080400189150c96222c1aa402794a61dd452580031116284c3d88077047a01bc5b98087148e29445268141149a0c0c26d802709fe28fc02e82c907fa2c0c50e8a030802023408c8072810f222c5098a4d0eea2dcc16483fd14a234840a084db047e0c2c50e808d121901be03b8a4d149e01bc52881a309f2292c0018a530eea050426d826f099901be5278077149a08f416483fd147e294c3ba8a4b0006222c50987b114a2050427c89eb02da01bc1818495188e33cc057844b094230a2037ca4f14a61dd45258a5109f201dc52684db000605044458a471226021c03b8a4d0a7a294403b8a4d059201bc170819e810f0d5431e406f87fa021c03783ac81e3314436080f0847f222c5098651028508f63ce823c83af075c0a1423d948e294c5258003026d08ee29881f58fc62e241cb81f483e305fc0f8423983ca0a22119c7e3171207ba084c95310dd01ce03983aa819f0a8c4a980ce80e701cc296854b052a042210bc09107ca140a0f6c7f703d907a60bf81e8841f23140fa420595961a0c74288f8838f3a140e342018346065c60d41ff9b5a291c3ee84c50cb1066e0d38e07082a066c0fac7f115aa05fc5b581f185123ab40f241ef882a2b543f88b6b03db05fc75681e9871e0796341817483c7387414241e1874a1fca0eec3a51d3d074e53487f2838f29a474f41bb9c1a388a0d3ce0b0fc9066e7058e228317169c3de41878b4e1eea005c00b0f75060e3db87ba82ff3b7c3cd41779dbe1e820bacedf0f3d05a604a85fa82c7284c529415795d208e2026c04d148504be097871e829b248c5204147897a294a0a2c589147d04e61c58a44826314fc52241098dd22912083c85b147d03f63f78a4e819b035406640fb8766293a074c10905a103561508578819f066c5f140b58a521f8a04cc323148d01060c68299008102164d686ee80ef2944525800300ee05f4529407780ee000c04284d914a5021651f8299013201745258085016a293c0b684f90006294c3ba89df111608e43c18097081e2e7a05aca1314a502665258003016a2c043298651013102d603b8a4b148e203c00180b505e6294a05aca4b1426294a057c64b0c9a1b9a042c07714821ec437084c91496000c04280af0dee1c8c3948a5301321dd432888aa815f02bc03b8a4b0006294c0be888b09b2293c11d8669147d02be042807714821ec437084c91496000c523880f03ae026652987751a5502165258a1314a501de5288a4b000601dc52784f9010a294c3ba89df1426222c0868b270ed6) (ReplayFast.packedGroup 6 0xea4060811f08d62f9c6678ce316a22fdc12d8dff0102069c56a83c11cfa2dac3fb8a4f149a323c521809902fe3a94753838f095626040ba87590d061e4c47c8df51d0a381c6548085160d01ae125859080672f444a580328053294c0148a47181e01aa102c5611719079660488c1036a307c60e899b0d6e170a0f1ca4118f61ad43e14189911e1c9a0a4c24f1be502666ff825b034e07ba042c41515aa2dac3fb81ef02fe3a94753838f095a260c0ba83e9040901ae1048a4480d3293452081e50bf900a6529802914a100ce5f8814917a100a60c48243149600a403585311bfe37ac6638bf1023e333c1d480c108d61dbc2b08cdb19c608246828b5105a223140c3839f03fe14a43f08a4f0b3a3a445098a47013236640198e2915aa0f040348893145e30241498df31c0e2b2c5fd8eb503e101a60148e910312293c2ce8243149601ac2988dff1bd6331c5f8811f199e0ea4060846b0ede158466d8ce3041234145a882d1118a061c1cf81ff0a521f847148ad507821fc404c8d990066284c6478a4303c600a47488189149e16741218a4b00d614c46ff8deb198e2fc408f8ccf07520304235876f0ac2336c67182091a0a2d4416888c5030e0e7c0ff85290fc238a456a83c10fe202646cc8033142618f45238c8f14861c1440c84c702be31f4342828d1be6381c5658bfb00d20edc3d2808518121f2c4b586670c15078e26a862d0f7231f4342828d1be6381c5658bfb00d20edc3d2808500423022042cc8f17e21a142b08cdb198e0acc52140699d6a146a019cdad0ac2331c5f8811f199e336c67182091a0a2d446d08db70312090c525802900d614c46ff8deb07520304235876f05a223140c3839f03fe14a43f08a4f0b3a3a445098a47191e290c5208c7b0d6a15cc0348eb500661e9460b8df30782381c0f18084813306241218a4b005201ac2988dff1bd6331c5f8811f199e0ea4060846b0ede158466d8ce3041234145a882d1118a061c1cf81ff0a521f84527859d1d22284c6d68a47191e290c06481fd053e135475a8c0904e2290463e868504fa093c6f98e0718320f047148acb17f607c2042cbfb03e101ae527892d1486291c4d4863d122603ec1d382fb087222fc403820900d605bc3998ba90d2a0262035ca47100e27d450989130ee222fc445806b102e1354142406b948e26a4509863d0e8623ac39688f1069500a61218a4b148e290c1048029147e0a7c01040299bd6331c5f8811f199e0ea4060846b0ede158466d8ce3041234145a882d1030e0e7c0ff85290486292c5098189148e323c52185310fc638a40428dff040e01ac63e868504ca224c44a8029101e206475a8d99051a07546f98c0905660a2a014ca43149609944498243112a225c1bb8c8f17e201ac63e8685040e02146ff8a47031208247148deb0752331c060811f08d6061c667876f073e07fc294856119b6338c6828b5105a214c43f18551142618f46d68eb5055e1f2c5d48c0902de059413e824f1be60a2c12a8d99019223f417784d5196611342ea8028855f290c52582651126090c44a88970412284c1088a9a815f3ab40574265991e2fc40358c7d0d0a081c1058deb198e047c66783a9018211ac3b7856119b6338c1048d0516a20b4429880851bfe23140c3839f03fe14a43f18a43148e06241218a4b1c522b541e082bb142618f418983ff11fa36641468df31c0e2b2c1578819102e3ad426a828b0c5a0a0c13287cb056909966cc84e51a0a36b45238cc7153631e444b82370432343c5b38e7b1d0a07740f888e30e720992157ca43148e06241218a4b041238a429880851bfe37ac6478bf100d631f43428d050ac2331c08f8ccf19b6338c5a8863d14260c4c47e828d1be6366410383a9018211ac3b782d1030e0e7c0ff85290fc6240c604827d04aa3ad414542658c320992035c207010a37fc5218a470312090c52582091c5215441a08deb198e2fc408f8ccf07520304235876f0ac2336c6718d0516a20b440c3839f03fe14a4509863d0f721bdc26385730b0a04c409c862d1d6a302422b85f50cf6086c5b488130f8e2ea43ca82930822200447f8df3079e1d5c035847d08f21204165819b06f639ea103c0851bfe290c52381890486292c1048e291bd62fc41d48cc70182047c2358187199e1dbc1cf81ff0a52158466d8ce31a0a2d4416885310fc6284c31e8c8f148231ec3dc86f7098e161409886851d6a115c2fa828d1b3237cc034828a810b290c52381890486292c1048e291bd62fc41d48cc70182047c2358187199e1dbc1cf81ff0a52158466d8ce31a0a2d4416885310fc6284c31e8c8f026e244c4458b1105e602146cc85a5102e3ad43e587cd16161f1c47f88f109aa30241748bb3148231f4149868504fa37cc12a8b890fae2b5456583c1055d02166f58cc717e2047c66783a9018211ac3b7856119b6338c1048d0516a20b442988a431496291c1218137191e06245888a130c7a0bcc40b84d50c5a1ee463e8685051a37cc5c48187073e07fc29487e31c522b541e08a411226222c2d286630f5e23c447f8d991536021444b8acb040e1f5c15acc09056709f412a40859d6a0214157c28503e23a4c5fd4085930e0ba42548084855b023c486429f8192284c016877b16710a766898b168517231456a83c10f4a0edc7038acb05150a4e6d68d99023e)) (q (ReplayFast.packedGroup 6 0x136c03c841d09ee321410480851496285c1328a4104222eca040c4db06060b141ae833880f301e40438e91149e2fc41d48cc70182047c2358187000e36643e782091a0a2f9c32c80850312285c604802906c639f45268ccf1c52303c6d788d51366158466d8ce316a23684473825b15aa2dac12b8081072e3ad40728e8500fa055c0d24079810e14c46ff8bf10752331c060811f08d6061c0038d990f9e08246828be70cb237ac29487e1149a0b2474880850312285c26d8029060630241b18e7d199e38a420a8cdb0ac2338c5a88da10202231456a8b6b1d6a01f40728ea51d4e3a1425684ab15962c4c70388c300f1021e1048d0501f606246078085149e3ad4714887913ea285c66d85610246021a0abcea505163a9a043ce7d0052001c1b18bf10752331c060811f08d6061c6cc87cf17ce19646d788d5136619dc6678ce316a2368447380810fc610547488a4f010a285c6048a3f149a323c52185fd1392290463d81e302ba1ad437b87b90b7a180c5f98df5171207d456a86150b3e1ac404340fb800e08246828a43010a06242b08cc717e2336c50b8a4d09b600a41818c091c5203ec75a815681f7292c445863d149a0b2429e84db060603ec0db8a1b05fa1df4428862d03ae168c63341578752030408f846b17ce37ac6cc8ccf19c62d4408081870f9e19642948a4d05923a445278e7d11ce37cc11d8ea51d4e055c25684ab17e62c4c39b418984122912003ca53149a001c0c4841d14a106260038085041200a4521818914a2291450b8a4d09ee08042b98a4109ba07243be877b03c908065228a17147e2d741bb82010efa1dec5564201947e2d741bb8a4d004a13dc2a88a45142e12d41008a45142e04aa100ca4102b6137412a8ba9153632141888a0e83cb292c556825108ad0726522862f090e1b141df8c85149623f422b85d68313001c0148a43041229140428a1714a213dc526818909ba23244b48599041a223a0c4ca45142e04ac5204007800e29420b4c2830f7207220b3c2830f7208020abcdeb1cfa293411d8ea7130612b42ba87e3082a04e673e8a4d17121f5c56a8acb16d63a14072c7f711f2023201dcb6b1d4a3a9c3fb84ad130605fc1f4820f0511001e5268a43041202145228a17025629040ad8a4b11fa18f42be800704a21f2c0ea84d50a4231e42f388950a7a24e4283804b01ca2bca003c085191e2fc45218209148a285c0958c7d0d0a29047148e91149e15841d48cc70182047c2358d0517ce09e473e8a4d0052333c60481e50d2e00ec6ff8007181e3ad46d78bf70486336c13e8da30b36020412d81a7072e2b545b587f702fe0a240ba86831d5a23e47528ea71d0a26044c184ab18060692072c0950aba05a2003cc0900762fc41d48cc70182047c23582091a0a2f9c13c8a43199e02145228a17025629046478c7d0d0a079434b8e290ac237ac2948cdb04fa368c03a8eb51d2239f46ff85310fc210544628ad516d61fdc52780850412291450b8d05149a00a46638c8f14862fc403e817f1d4a3a9c14484ab130212b44c181750eb218a41828683000e059c47c403b949a290c1048085148a285c0958a4109ba292c47e863d0afa293c4b4888b102a2bb4245862d0a7a050411b828300761dcc0728a4d148213740ad88c919ba0622095ca45149618f42b986f70d9a04e409887cd02ad045e525812b022e18ec2fa4085841202120f7c5f10e450216014808505ee2932042ca5314a200a45218085149615cc52081ef149a23240fd8283041a223c5df41fb9496084431641ef949a29143e588ed042217aa042ca45148602143dc8a4b042218b20abca4b14261ee42848977093629fc47e85810ec21f6c0fd8343042e1b1c29a86168133088421b8d18810b30247488bf10752331c060811f08d634145f38279148a39f46678c8f1486290463e868503ca1a5c0428deb0a52292c7148a1319b609f42b08da300ea3ad41038bf10752331c060846b1a0a2f9c5218c7d191e1a145208a510052291455e8a4f14960264215827d1b4601d45098e2904f21a5c2948e911cfa293444581410aca1df42fa8a1b0456239c0f78df307da055a103c07d1d4a3a445278e7d149a323c5218bf11bfe01f429881a71d4e23141038983130212ac70387590c520abc6f9415797aa055a157c0070c890a4e5208bbf05362bf42ea409994a22904526815b139102165208a45010a293c4fa88790bfa292c5098122810b290452680291486294451f8eb517e20ea466380c1023e11ac6828be704f2333c6478c7d0d0a079434b84dd02b630247488a450a7a39f416484611c52303c6d78cdb04fa2fdc12785611b46090c0408099010a3a9c4cd86b1175508ce6cc850083df39f46638bf1023e333c1d480c108d61dbc0c3839f1486290466d8ce3191e31f434285270d2e14a46cc81010fc609f46d085010c8a37cc5c4802906c615847488a4f03de3a947538981130618a4119428d84122912145c98313022fcc3148736850b201428041e3991e078c5214033991e290c5f88a4118fa1a1401942338fc63a445278c7d148239f45268c8f148614045ef8df304662e247528ea7040e260425588cb0fad09c65f8888c84cb293429e885484ab11ec23f846884870d8c4d942079cfa29347488ad516d60f043fb817f071e05d434188f91d0a14c456540859d22) (ReplayFast.packedGroup 6 0x27e5258a13162204aa028ca4d0076031c60782c90a7a29045258a5109b608243dc8a130c7a161400382a71606054c0288eb5149a00ec0638c0f059229045278a4b14a2136c233853d1606015c6cc8bf10752331c04280c118f611ac3e782091a0a2f9c32c8deb0a52284c31e8e291d22302473e8cdb012e368408081331bfe01f412b8531118a3a9c20a8ad5095626045b58b130d4203941b38805024501465258a13147e18f414c87b90622100c044890d013e0dd41ff84c3039e32cc02885b08247048c7424133949a14f4525888b05fa17a4047890c826310dc1d78a5b160904ae52584650c260502091c0e11691031e1048a4480af00ec2928056810715545eb40578106099402b8a508107293401d8123181e0b2429e8a4b101e284c1d088fd0c7a2cac2be851f082228fc0038a4f14a2136c02b815b010617f400984610856031c1088576818f209406382c90a7a02242b783af065627f2063c29b0526089401e821b046206fc48484ab0bee072a02bca4d09b600ec0918c0f059214f4525880f14260e8447e863d165615f428f890f142228fc0038a410b761ee4655849b110629fc3b08aa5075e0d0c18b832b0c2e106427680c700ae134409585ae818f28fc58181ef086e07cc0d88b7080af08540d18057053501ce6638cdb0ac201ca02bc057150d004e52685fd00262324214829b018e013a091c2091489035e63d8bf101ae08f2039c0730b7900b64de862f14261b34016411b94a2107452b403b94a6001c523803b149a292c0698a51083a295c1088244810f293426d85c080a7325c523403b94a2001c52384ff0262294c5268a4b01a6021c318805314ea0c444b78eb506c62fc41d48cc7018208245228a4f13ee02146828be7073e0cc46d7856119b6172c63e82a1199e338c5a88bf71366265c613818d1bfe23dc71488df1d2239f40b381fb19221a14402859b0d3200ec03e8df50c2a2a745f9405394a237ac5f883a9198e03045268007149e021c0988a4b148e294c06982090bfa291409189f7010a34145f3839f066214a40c681670ac2336c18184ff184e38a47488daf1cfa3ad408d8deb17e20ea466380c113ee02141048d0517ce0e7c19885290ac2336c5228a53010e36bc0038573192201dc6678ce316a203a4029411b98fa0a846678ce316a203a403e8615004216e408d412394a6292c06989f51116048a098ca4114a6021c52381310412172c5284131800e021c5f883a9198e030463d82a108d60214667876f073e0cc466d8ce30ac229046d78deb0a5208245228d0516a203a4029ca4d0a7a291c5298a4b01a638a47488a4f1cfa294475a830309fe04c45238a5106063ad4526853d059237ac5298a4b01a618c47148e911cfa014c445891511ce29bc6f98cf304760ab45ea413180fa309c30a8bd50d4a16dc04783e3156e144a01dce7d034e10545268e07033606ec56a803a819b331c63d80cd0261034e0828a1301a60d6c5284053949618c426c8a8f148a041402941318ac22d4208dc62f149638a426c88fd00fa2a7429741058ad232da029ca5109fe068c525853b16520c440294097998e302404b40fb998e30341024087810e294a04bc2a3199e338c09f8b50810f29445238a3f081e29340038bf1029a03ec0c68a4709fe0c0c04380971b32056c26d8825149618f47148a4f04e604cc51f829900ba317c09c817b1a0a2e1c08288f716be08444508a70812f056c26d818d104a292c31e8a47026613fc1818a3f0532017447e840f0a3a317c18e831b064205ec49c8231012e2e1c08d866d16f2208c65d8a0e810f292c003818d148e13fc52684db147e0a6402e82c90a7a055c2078a470a7a06340ad84ff09b60c0c51f829900ba147462f83eb0e1a33741368211037a021a07dcdaf148e001c5f883a9198e021466d80c113ee053452085a11bd6302463d82a3199e1dbc671856102b2068c6828b5101d2065c1cf83310a52293475a8a3f1d2239f45258e2901f6290475a8007147e0a64523805d026103ee50988e71be608ec7528ea7095a103c07d4159800e291c51f805d0532293426d84ff17e20ea4663808519b603044fb814d14821684164853d02ae034c50b8deb181231ec1518ccf0ede0e7c19885290f723ad41b185611b5e292c714863d02b2291c1818a3f053201742078a7f182a14720accd9911aa229c20780fb9b3230241518ccf19c6291c27f8303147e0a6402e8daf17e2147462f836107d6349438683ed06ce207c01887890b7a239c07d415782b229320a6ca4d0416291c27f84db060628fc5228791084e031c415412585ae0492082ca4d14a2056c5238deb0a7a0b04082830f0bd904165238cdb198e302463e82a3199e338c6d783a9018227dc3b788d50e7a15845a88da11b6e02143e786590486293452884dd09fe3ad446f8a3f053201741a98c5f175a05ec1f6899b06ce207c402810501f737cc07d41398416291c27f8a3f05320174136813907e22a141768c5f029904c63dc8a3f1d22293c73e8a4d149638a4509863d11fa04c42078a7f0d9a1d843ed8b87093201f209cca3f00ba0c3436080c7129904ce5098a4a81f739f43f184151d22293c52681f5027204cc30a408782d2278203cc24514ad001e5298079000e0824525802114a101e603c8a50810b03040c3407980520c0c5218189149a)))) (q (q (ReplayFast.packedGroup 6 0x2b46f5820914a600ec525888b00ea001c04689ef11e223fc4f9871517e20ea466380c1014227dc04287cf0c7a29441858eb50ac2336c7148e93149e34143678be70f5e1ee432e86630cb20ba463e8c1f0a520a846678ce316a204046d0806900fa22a4637407d981215ec2de80e11be601cc11d81091cf601f4077818880c729043a787b90dee13cc1f08a5f1346264403182b10db219ec1018223130a01fa019c0a1149618f40198a410f72084410486ce812f01a46f58eb50ac23a4c3c488e71be601cc084807d17e616f41048d048067294c01d8a4b111601d40038211011a028431e8033117a1aea019c0ad042201d452780070142292c5288a4709ee0d8c1528daf1bd618f45298eb50ac22fc41d48cc7018227dc66d8e29010a3a4c6cc87cf0fba14a410480211a0a1b3c6048be70f72235463e88a7012e01a44738df300e6042403e8bf30b7a00cc2bd816d053201744cd8750815b01d40038a5300760284525888b0c7a032c4ee8211117a1b52020c56119b637cc0208bf30b7a008c0f140a582ca2ea2041c299149e05b427c83a301be02b4524400597e231ec3428cdb198e001203aca5301421dd43d98139149601d4137862c80eb294c09c810501421dd401d8a4f148601d45268a5109f2107426d8a4b14a218f4079830b099501d65298139020a02843d987750076293c4ef8a51164e10ac49a89370c6a0c2c6368a4102b2294c3ba89df164e24d449b86350dfe220c11a80751166023451f80a502da0a64041415984121cfa09cca4b14a2028452987750076293c509863d021a0c2c1048a5117d22fac52184f904b9042e08680f306160dcc52640fb93562fc40d340cf998e290c5f883a9192201dc6678c0704e2056205bca4302da0a5a050c209148901d652987770a1a34aa02ac0550a1500ee01d8a50809f033c08f403b809e293c529803b041229140888c0f148d00ee51f82091496294c01d804f0ae6291443f8a1300ea293c520820b0aa202dc27287cb0c5e0aec17184f715de0bc41e7809b014222241a0888f043216fc01e83eb038a05940854075981e291a027c075009e293c07d8023005103ee01d8a5304122fa45254075949e0444027ca530362013c5098a4a809f01d46d68a3f036218bc4d58c070a6237ac01d8dff1d26294c5f883a9041234142b98bc3148231f466380070052013c46f8367036a030413c84fb01f620141688697049e05ac29487e11c522d2475a810880eb28fc0d8862f1356301c2988deb007637fc7498a5317e20ea45b28a511d6a08246828573148231f41508367030a18e427d818717ce0e7c0d280250d2e293429487e1178609f46d1807502d604e20d8c2091489069666d8ce301ea2d440d28d0911ae09620d2ccc7147e26ac6038bf10369066e07481a5020100ee5218a4f004600ea0cbca13149500ee01d819b1486000c0038a531496303c52386bf08560844194403b8336294c01d8a13149500ee2988dff1bd62fc45218a3f1356066c00183a9192201dc6638ccf180e09c41048d0502b218e413c846b17ce1a5c29487e11d6a001c7498a5319b6158401d85bd1b4601d40b581399c52065c09c41a797220b940d2c2631b5d066e1048a44832f1e5c32285250465055e5218c9102ad062664782e4830b2fc41508381051d031e5228be9018d05ae6ff853111890346522862f01a104be527892d1426107c046812f08ad059e5f88a3f180e26ac2bd403b9922290c51f89ab0075056616c88df0199055e46f87c282a737fc0f5408d94a6023437641399692042656a8139078208e473d8108828f13dc3df40d194a6143436680d1144624ec0a3413393ae264c34e41099d0a07740f8823f0b3a05fc749810880af058402b40418fae01f4039806915aa0f0409981e90472285c73d8040829b154404d83e31682052e5bf88ac811b2cb436a401f8202229c16c801f02961a82020c06900e6105456a8b6b0fee0104046413f85c633da09ccad5078204ce5fd81ed020a07c2095c60f172d048e06a8ce2820f154418786c102d6148a072cdff0a620aa206bc6330c6220aa063c0031485027e11c8e7a80fb1f5c68e40738a622e22034c5310fc5015e0aa818480a315843c4404f947e26ac6038bf1199e033c0834007800e294a002c5bd00e6001406b403b97e2301c138881e80270fb40fb400794a2015c0038a4b04120082003ca4d000e039420e8a50800f3a440728a4d00a2031c02b8d990076292c7148c0f0c7a284c04f801314a239f46f58bf10752331c04280c118fa0a8423587cf199e1dbc32c8529000e336c52684eb0a7a056c1648461007601a41298d05012e04040278eb500f9013e29e8bd5009e023c1f18ab71655022604484c2809f14f47538bd5095a023c26140138076031c5258a130c7a014451f8057000e29343dc8a51002616140918225009e343c22b8b4e8247014446485ec813f027c52840e58bfa01460038a3f00462934528805108520394106840281cb2fc41d48cc7018231ec23582091a0a2f9c01d80c7181e37ac02b8d991482292c0288a51149a336c04b81011b42027c26d8a131c52302473e8eb51d2214c46ff88c515aa2dac6cc83a9198e0214060846b0f9e2f9c32c8deb0a521f8420a82c9149e01f40728ea51d4e3a142568983095626045a4861916261a845ef83670509) (q (ReplayFast.packedGroup 6 0x3a4404b82bb0416054c5f985bd0062083410c803d12360ccc19f83eb01360f42022ca4b14a60824063402d8a6237fc0b8816b15aa0f045e481868053027c08d8e908047294c1048a451496284c31e80290d9a004c0638007125a008c10880f080470824522802914a6292c06380070c7a284c0098023101e07f41d08c56804738a4022802d0532028c5eb81610416039c2988dff1bd62fc41d48a530412292c0638cc7018227dc0428d0517ce0e7c2b08cdb00ee31ec15088b516a21a5c62980231d222914509863d00521b3400380130b3a29446cc8101118a2b541e0809f0fe22b2c0408e07051203bc0ba809d16d639ec29e80fb086e02541ba8b2b08060ffc55b86fb011e0fac5aa8dad0ff503ee2b08d050b7a336c5f88d090d6220142bd8685189e302203bca530412292c0638007005201dc5228a13002624b431e86cd042203c65228bb30dfe343203bc04511be039c2988deb005a008c74880a30532294c1048a451496284c31e80290d9a031c00380130f722fc41d48cc7018227dc0428d0517ce0e7c2b08cdb0b3a37fc528820b17ae05847148211041a2ecc36784030dfe1c2c3888c9108ae01dc0468ae9062622d44f889ed13ae23f41ff8b511b32008434b81011812314c4628ad507821fc404f808115960a24703817501de02744028b6b0d1639ec4cd858d128a1bec4d08605050d039e5298209148a303a016ca5304122914525802914a228fc0168020808b082452280290f72294c5258a43042218b2014c21101e2028c014829901ce2904528818d09ca294c1048a4b018e001c522863d142603ec2ec816100ae0a0c13d828117ae089c11486cf0a9e203452c8045186903ee714802901e2008c7488bf10752294c1048a4b018e331c06089f7010a34145f3839f0ac2336c63e82a1116a2d4434b8dff01ce37ac2988c531482291431e8a1314a2004c07d80f1014600a414c8a4114a206342728a530412292c0638007148a284c07f880d04162f5c15581d1178d03fe5298a4b041218b4528802904a6039c07880a300460a64520818d09ca291407f8013135210dc52982091496031c003892d148a18f4509855509c204bc52d88190a8632cc39a829c81ff2f5c0e88169045a08bc26140fb82ae16f4041821d118a2b541e080fb165623f41ff820b1b320aac0778d0f030903ee5208a51031a094c272801314a6082452580c7000e24b4522863d142603ec270890909860b0c68083fb07ee15140e2804b026208b40b440fb886e38a42988deb041229145258a53142637fc53380e11c0e2b2c04f40f194a608245258a51147e149401040e794a608246078a44805308445218209148a294c5258a13018e00a460780fb02223a445f883a9198e03044fb80851a0a2f9c1cf856119b631f415088b516a21a5c6ff8deb0a62314c7148c8f0d0a2904003863d0d9e039c00989a91426203c508851f03fa0e84487884905de1464375850e81cf366407381011a0623144028ad501de0f047038acb013d039e1048a4514a6292c509840f0682004c0638007125a2404073880d09c203c443840e7881e294418184e501fe0f3c1b8833d01ce336207dcbf10752294c1048a4b018e331c06089f7010a34145f3839f0ac2336c63e82a1116a2d4434b8dff148a303c6f5853118a638a40148363191e1a145218a410026001c2ce863d142628fc603829f12321f2c2e9819b04fa36640a285ab118a03bc3548ad51c0e1c741e08acb0b86078407d808102a60a241348188834b18442f641779cf605da044ca4d0a7a294426d81a31482094c2c5819304ea17f42148bbf055602220caca450006065452141879c0e2b2c0c38105013f2fec3fb8081013e0a220c5cb6b0102062a0caca5317d2292a0c5c289031302740ba418797f61fdc040838f013f05d404e80ad013e23720c2ce07159604865fd8a4d1cf6167409040958986296c04a817f942618f418981df08ad05de0e3809c82b32dac04e409f813e39f2005c34500150526320800a827301dc3204125816e190208ac0830439044e6ff853100fa0d8c03f410f82c22f5c10886268213336c2b0818a816702cc39881af036501f66d68a4700fa01fc083c4c511c903fe20788590692191a078c125121103be1ed81aa81c336b40a440d58606227a065c04f01fd01de1d48077023d02de05c8a09032902b67578c2a81433ab40bb409d9d5a30aa04bce850ffd020e6d1867481033ad40bf407f93661f8203ec69b0fc101d606a84fa80df2f7c6fa406b850609dc39f406981e2291a031c0810b5101060838a4e80770594035403395ca292a00fc81500dd004e52980a10026284c525401380760284525863d0026294c51f8a8f14a228fc104802080270284525863d149e29440198a4309de05b414c84f900c601d45f883a9198e030401d80070142292c4fb80850066290c6488077199e1dbc1cf8cdb19c63ad452885610c7a294c4458e291d26293c3bd877d143617d45238daf054a0cc46cc83630cd2206c05b88d5134e290463d8d05136637ac3428b51003e239c04b804100262f42031c55110c62f5c44e809d022604540878433010500ce0508a4b0c7a00ec529888b00ea001c019831305e62c4448988ff11e2205c26a808d13e627bc0318a4b0076294c44580a100662c4431e82f3102e13542e48d990626) (ReplayFast.packedGroup 6 0x1465298a4b041229140138a4317d1013e5e68363179101365208c7b01f1012e3fd8028808b0274056859d1d26237201ec4030d5500c607688c6805337fc29885fe8047294c43f80291a42008a016cd21083500a6529887f1891008e3bc8142800b000c52389130026201c0c080b30c022da2001ca5314961a2466d8023148e2944001840f060600145158bfd17e20ea401e8cc701821d6c52980291496035c14c810915fe3a4427f805d0a620d8c6d78dff0412291468287b90b422f9c6f5839f0662314c0168029041229143dc801314a600f4003892d14a2008c523800509fe0c0c6138003081e09842d18a4b01ae028c14c805d031a05ec00d808f013229fc02280290046291c0028a51041229142d08deb06c6336c001840f060628ac5fe8bf1075200f466380c10eb634145f38daf1496035c3dc84ff184e09842d180a300ba0a640bd801b011e026453f8d9911aa229c0b585311bfe04241cf833118a638a456a83c10062001a022c2cd0ace06f40dc8cdd0a820844010824704be0132016cc7b054222d45a88bf7005a29143dc82110c5900b6108820d048a01a438e81351c5229fc016403d84120652016c06d005900a61048195000e37fc29880231b5e291c1b18bf118fa0a841d48003000a103c5288303148213fc61382610b46082468285f30fba18e42358be714562ff466d8195198e22d45a88bf700fe291402e829902f638a45258aff1d2200f40118daf17e20ea463e82a10c7211ac5238003000a103c5288303148208246828be714562ff466d8195198e22d45a88bf7148a294c525894701ae0d8c00980e902e237ac01488e4807b05ac56a83c10062055c2de8051179a37ac01640318046000c5288a470606001457f8e91002616743f88a53128e00c45228c67042218b2018ce7b031500160028a4314a608240188a4b0f72084431640319c52008c52380050006294c0cb81111d2208240ca8daf06c63414663800700262fc46478139023e11ac5f38cdb116a15845a88dff0a6209e43ee8bf700fe292c018800514a6000c1048195000e04cc52588fd0c7a323c5f88c7d0d0a29046ff8531004636bc52383631a0a04e408f8cc704f21f742358be719b622d42b08b5117ee01fc009892d1486065c0888e91007a23f4002863d041206540038a53032e004c43f8a61049100f66f5802d179a201413e8ca3194a30243ae86ad04a215f40ea84d5112a1bb463a86ba806336bc6cc88e5005a37ac1088248805323dc43f824914c23662002c2091489000e0028029000e000c1048a44805328fc5298031148608242b9400580622fc41d48c07147e26ac027863914a2008c52383631b5e294c6ff803d18f601d4022853116ca012c00185a11bd60824682857317ce17cc0668c9106622fdc08980e90ac205ac0028bcd1792381c07283c100ae18445258e29159600a40cc85ec80af008c6d78045148e00c4528804b0b4237ac51f89ab180e2fc41d4804f0c7200f463d8075041234145f38003019a03a40b58a5316ca17cc1988bf702260d8c2b98c910ac200145e68bc901ca0f046ff8e070a62004c2ce8e7b03a602041448175013a071c7148aca8097294c51f8031148608242b940458412291201ec0130b3a00c45f883a9180e28fc4d5804f0c7229440118a4706c636bc5298dff007a063446f8045000616846638deb08d614c45b282091a0a15cc13c8be7019e32443ee8bf7022603a4138816b100a2f345e48e0701ca0f040258e29159600a2025c023148e00c452885a11b5e37ac5f883a9180e28fc4d5804f0c72000c663846b1a0a2f9c5298573019e03a40b5836304f21f745fb811316ca237c6488271100a2f345e480e5078237fc70385311cf6074c7148acb038e0284144809d02e901161048a44807b290c0188a53147e08242b9403194a629440118a470606004c520803d04e6139451f8a4b0c62012c51f8a4b1356301c5f883a9009e18e463e8075139e0e04520803d11be05cc1cf8023066214c4528818d148e0d8c6d78a531bfe38a401880d3008a29440118a47148213940c981a4808b291468280c701ea331c5fb8113100a2f340b8816b15aa0f040288deb1792381c5658028806338a4009859d147e292c31889ab180e2fc41d4804f0c7231f403a89cf0702290401e88df02e60e7c011833119b6032c2b08a51148e13fc1818c271b5e294c73d804500062d9466381670f122fdc089841500a237ac074816b15aa074c6448081051205d404e8b6b1d220b8c238826700ae08840a6803080972934003815b01a6031c1738089009610ec3bf812a80a3008c5238a510606063427282110ac501161048a44807b290c51f89ab180e2fc41d4804f0c7231f403a83811482273c5288023148e0c0c1b18daf14a637fc0098cdb0ac2048c5c6839f06620114663800702ce16740288bf7149618c42988113041229146828b6504fa2f340b8816b1c522b541e0803d1bd62f240168e071d222b2c0f08081051205d404e81c71cf6051c1088486807b38a452187cb0c62004c529892d0b3a29440118a4706060d8c6ff88f710fe0ca43068aef14c22fcc0378e071596078404f80811d221d2c14482f112c2165c0ba814702ed00c673d8deb0a62158452884e50046291c18183631b5e37fc0098d990456239421b8bc91c0e2b2c0e38121015e))) (q (q (ReplayFast.packedGroup 6 0x645208d3304a6055411084370136189403b8555146617b4117802100b624344568023863623a2004c00314a2008c032800302c6293c00e8249015e008c42b80cd018613841fe888301ea00241f1871d0c4a01c42f6816f044a036c64340098006058c527801d049202bc01188570186033444180f5148e150412f8019001229441fe80910442010c31e806b007a24645d9800704da087c1098049080600dc19b4065845e34ca011c00302c6293c00e832d049202441fe802301860334004837703f229440918883121a2ecc10f8213006d00f600180650aed008e0018163149e007412483fd01222434528802302c62944523864b12321aec0104023947e2e94093400994a2293c00e832d148e058c1248deb015e04b406c8a3f180e192c48c80090046331c50480c10306291c48c864b019e38a46d685311bfe058c42b80c313ee08246378d0519222f9c05b839f03fe037a004c0f70006058c527801d04920ff419680230122243416580d9147e2464528864b019e002412583770186048c4418209004201ac068803d132a090443b810681ef1aec01040df823a314c07480dd82d6035206cc00302c6294414c8ba50146017c2a0810e80bf000c1fe8091024e243200ec01d0006058c0598a4d106a29442d08a470d9500760018951149900660018a5101b2021c52884f902da006402f80030aa200741fe40d9949e036402f8a4d09b60b1406e800300be293441a808714a2168452381630d95037609589af028203dc23340d980060ff2043c00307fa04c202fc00302c60924057805e803b000c0b180df01b210ac19486af0a8202441d580f701ba121200cc01d0032293416280868267000c0b18a510e2e1aec18880e282630ddc0598d00825b02bc194832d0255017602e8a43148e04bc0988a4111a21bdc096820904222eca098c00314a20c0c272804706760fac46783e28153000c04580a90a7904be5238a51006a049e2f682bc806b000c0cc803480bb000c523805d14a22e9427f840f024e17b2096c16311a1045e52182090dee292c0b1821106fd043e0878a528067045c52940138066294a003c51f14a5000e0018a4b02c60a32001c013000e02bc0018405149601fc10886ec825725440014129998e336c2b0810280c70c544798062824729040c680030122011c1188253098501160e3823f008a015a018c48d090600c41ac41218822291c1718cf68153056c13f8af2814f029c05481c081ab39ec56a83971d22293c5268e7b0b3a035205acdeb0a6202d208fc80f018d009e5208c7b0dee009a08eccdb0b9d040e45a8102820f117c083411b948e103c00a410396a20824682401b948e0c0c00d40bb948209fc0a78a6480570244520827f008e038c4578401057a1c740818053017600aa067c12d027604f40b180ce81ab1fc40ac8056805729040c8802a80ab291c1818054810308245f48a5280af015c0404085948a0214529407d81aa2942036c06d00f9008610480208227217c529404f809e038202bc17500ad014602d881c800b01440024027804e294a02fc05f14a500f601e8a52821b04dc529410b9146294a084c1fd14a5041e3218a52820b1c0452940ff8f92294a07dc7d514a503e618f8a5281eb0dac52940098012294a079cc0f14a503c644c8a5281db136452940eb8a4a294a073caf914a5036e2a38a5281af2a4c52940d38342294a068c85314a5033e33d8a52819b224c52940cb9276294a063c2f314a503161858a528187225452940b390fe294a057c92d14a502b64ef8a52815724f452940a5948602e4604809308b1009e5228769004d0286526811d0db21c4a029ca1f1389005600a8052813f10442d24015802a006422a4099947e1f2c5bd404d98f60a8c6638c8f175e03ac3c48cdb0099006e1f58a8a802f006c00b8a4d057e021a04bc1550422215c57a4095948e13dc09f408f8aa20292044c21115d1021650987cb0a862b72033c0fd0bd900860108a5280cb28fc05f8128806f068c048840300ce0af4061803680930124032810280ff222c529407794a601dc37183b080ab0154110406f8ac2336c6638a09018227dc037407b914e1bd45ba810680f302ac05382408047008c00240778a7a32b45a34075850609dc3a0406f8546036a02fc3fd05863404380825e807b292c509864b070900b637b87070b5900ae520827f008e139441089cd007a0712013cbaf18763022003c005000d008e10480271489001652580050c7a2d2a002ca51000a13940378a470006244c009802b020a294c011826b1116348418580c5085624ec4968a6f0eee293468782c916e605441558c80805700ac529820917d100ae521807517290016002863d04122912002c209000a2fa4529400580ee04145208a43148a1f040378a470006244c009880714a2294c13589f5111605f43ba8585026e0c2c215802d0daa070c52680f30a42034430082030a82276c26d82c900f600ac26585e908c60f34568817f069a13e4561815d03b223c402f8005093e1b0c427886d0d92063c31084df070501de5218a4500eb000c528801314a6284c0be8775021501be525807514a61dd40cb820900de290c009800313ea07345268a51021a01e2037c06f149501d61048a4480df22dc522406d86c601fa026cc8f009a290a034c38d1409015e1c781050511) (ReplayFast.packedGroup 6 0x2d400c801f00e60e5c0628e29000600040868d99001a2934108832d1d260ff40088e7b0012290c0b18a5115aa01145b581ad047e015c04e8ea51d4e238c251861908022e846d6840f00561bdc3dc8bb303ce046459d4019801a39ec526811102d638a407083970031006e108800d149a293c1968dff0a6238a400d401d800600245218a3f0f96000404c821102c6197c33087a90e06321c189401b98a6037200bcbe704123412008c0091486020400880b300fe14c406680091486030c44b8deb1bfe323c66383451a06000400681630c7a005c3e5820913ee28fc6048d05014a023c5048be70be60474527869718a6006c0618001001a29340048a430216321c5b485d10df1006e63e8e29175e0354402811502d5005e00880091486033406188970422058c10483788023000c0068a4d0422058c04685550012290c048863d00220a543e58b0b147e01ac00b80af0146215c03c8bd6802f18f40048a4300221f2c51f808f149d004600180090422058c5218a51041200741bc8a4102aa00b2000c00d149a00245218163000228fc32587cb0022005c52780af0036000451f82110012290c1048084803706740018097003a290200bca47000228fc325801702c62944105820d003608440008a3f0012290c104808480371b046608003148e004400d821102c6000451f864b0012290c3e580750aa20b8c528800d149a0bc4010820901090086001816509ee023401080af12c2259404b84b28043000c0488b0d090a02f4058401b948e00442a882e3000228fc108800d149a0024521816314a20824056808515d2044c5864011800228fc3258017148e08440068a4d0012290c0b18a5100221c0c3828c87011a1aec0768555082200840ce8ae10922293c215823709ee006c1718041006100860088021001a293410881630012290c3818705190e023400b8001147e2944076864b0d7610442aa81a9148e2b7c12483290606158c2ad8a4f085612bc00d82e3006100866f58017000228fc528800914861bdc0768531191e301c09280b7001a058c3818705190e11ac6ff864b0d76104463e8e29029236bc523806f02520e7c1988bf700da03a40b580d509ee006c18181210a7100460b18001147e0024521821104120dfa000c003002e291c108800d149a0024521816314a20c0c01a802109ee008c04880fb022202342a8832d004a082412688cf0c7a1b3c2f68283000210c407e8921002205bc35d83871176090433285fb02ba00cc073402594a2291c01a800d149a08440108111065a154401284f70606046a011c00914860202010ca4f0c7a000c0068a4d04220084014804714a2139413f80af02c6092452380350046017c4e680a709c22ea463c40298422002452181630dee08245d9402184220024521816314821bdc1048bb2802f18f45238a51004200d400b8a4f057617b2012ca4f02ca019a00bc003002e00841fe8211001a29340b1812f020a2ba200bca51148e008401a801704220034526816306ee01fc07d820d149e02bc105805f0432138416e8858804329440108a3e802f08440b18009148600345268329085629445238249149e08243678017000613dc181806900fa0834490888e802f29043dc40158012290c52086b50ac208440b18a010099004637b803e801f281415e8052801b058c01480b30d962944006842702c600dc00a8a4f02b6137401480b3057e03c4044400d801200dc5288a470bda000c006800f0022016401c8117147d00565238a51004a291c00a830314a1005601b8a4714a213dc20e84dd06be1e4431e8003000a058c01b80a9148e294401480b3007a291c52884f70012290c3df8005006e02a43e280ab0196257c4ae803b0f9628fc00a80170bd90056001800502c600dc0548a51148e13dc01480b300c6027c00a403b8006294401b8029016600240b180d70b2e1d1c0bc803b00c61caa01ec03d00c616942088a51148e13dc04a8538807b294427b841d006e137401480b302c617b40b2849705be123c2aa860d0a562c8201bc0091486290437b8163042208245d9402794821ad46638d05004e2012014c9510005008e00183fd00b9007e077804f1b3204346d7401d8422082444d401b85c615441f182b70136052a00cc0e500520112004c21100060064523800914a20aec2f68ba5147e008407540198006002400c8a5100362904699825302aa088400e855101f10076001801914a2006c05d8009060629041fe8d3302aa094c110808b04fe011c31e8c6d0862014c51f81630bda008402d89b90d75006e001800902c6294400d800314a200240b6864d0c96194c3288051147e0444245855101fa17b200dc2910412082c106889b0f3a0aec3e58a788013000c0118163149e0074004879d0c9600dc1488a5109fe0c0c12483fd012202bc09680190042265400d800105ba32d415e810515d21bc406180a10b02220c6438881003e173402a83bd021d006e0018a4f003a00243ce864b02c600dc104889b0f962944010820d00460a4427f80af0bda067c112805b03b6006c61989190212203c43d80d30435008e0018a4f003a0cb4004879d0c96294427f830302c609241fe8091015e0f8c04d862500ee155451985ed0042097c02d88ad004603fa01bc003149e007419680090f3a192c52884ff0606058c12483fd0122)) (q (ReplayFast.packedGroup 4 0x323c0028cc7068a27dc00580010192131c00b8d9914820e7c0098659001e03cc01040038006002452187050ca6000440c815f0132196a003c00102c6001c66d80050ac2331c0048c8f001a18f4009400d980e02dc0814007800e02cc3654007800a18f40048c8f1486006400e800d0022058c108800914861bdc6088deb191e0014663834513ee002c0078dff0a62007c00b8bb3073e1a5c1098c53000d00461048026801b0044002863d003a2904007801f16aa14c46ff8e291bd600246478cc7068a27dc0058001042200345218163002e0e7c34b802118a6304400d87031b32321c4078a0e8027001400a8cc70422002452181630046000c1fe801f04fe294404880110002084c05f821f00c2100c69480870026038a011cd050d9e047405c80931811003e001827f14a20244008800102c601fc48983fd023e031c09983110416011c0074021800629445208deb1bfe14c4629801f0176001a00fca070005001e0018a5109ca011c1fe8009148600041a0827f1c5237ac0488011001a058c5aa801b1b32203c00388fd141e2474595808716860834029802f08062a0a00dce7b082a2934080816b01aa2b5408880451b5a012a00cc63d003a37ac002863d0012323c663834513ee002c000800d1cf6058c5288017073e020c34b807b0036) (ReplayFast.packedGroup 0 0xa4b000208245224001800e194c0b1800914861c1410880031822))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000400000200000000004000004a0200000a8000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000400000200000000004000004a0200000a8000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000400000200000000004000004a0200000a8000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 53, 55, 77, 85, 87, 90, 114, 157, 182, 234] 0x4000000000000400000200000000004000004a0200000a8000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
