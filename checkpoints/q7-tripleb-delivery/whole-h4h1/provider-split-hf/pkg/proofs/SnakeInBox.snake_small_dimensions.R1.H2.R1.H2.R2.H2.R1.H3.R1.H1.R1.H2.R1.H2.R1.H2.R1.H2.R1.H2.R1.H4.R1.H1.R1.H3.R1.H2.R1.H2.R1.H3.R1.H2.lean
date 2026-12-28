import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d61ec35863) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf05d9256)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12363f272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xde19c27847)) (.fork (leaf 0xfa1d432855) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10a60d264)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0xf61d439833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc8589310)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x104a07) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114e2226a)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x148689288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(conC h 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x6d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc157b2f4)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13c848)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0xee19c2b837) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10fe18268)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14267d4f8)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xea1941a825)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122894)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x137e6827e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728e3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b62f26e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1298a2)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x87)) (.fork (leaf 0xe21b43282d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf45e1258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbd5732e4)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xba16c2a853)) (.fork (leaf 0xf21dc33857) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10d613266)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xdb5af24a)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x142854)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e61ec39853) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x121812)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x134e624c2)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8c5)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11762744c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe65c5388)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf03de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13d8ca)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x111e1c436)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe0dba24c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683504)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1d439855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x107607262)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x123896)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d4d8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb4561234)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11f637270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xecdd2254)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1478de)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xda1ac3282d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf25dd256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba56d236)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x125643274)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd95ab248)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e675282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xffdf83ee)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xca58d240)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x133e604be)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc5a8b3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13683c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x128820)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b288)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x610a212422843084)) (.fork (leaf 0xde1ac2782f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce12423843) (leaf 0xfadee25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f23c)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12ce52278)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021e43a869) (leaf 0x15787e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x110e1a432)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xdf5b736c)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144681286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b41882d)) (.fork (leaf 0xf21d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x105e04262)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd1d9c336)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x140850)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb255d2b8)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1388c0)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xeadce252)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14fe9828c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5d03a)) (.fork (leaf 0x1da1b43284d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12d82a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbf57723a)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128e4a276)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20238440861)) (.fork (leaf 0xee1cc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10e615266)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdc5b1360)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14167b4f4)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14227c1081f)) (.fork (leaf 0x1e61cc29833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xce595242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x136e6627e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe75c738c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14c691520)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x1021c437851) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12f82e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc6d8623e)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14227c4e89b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe2dbe24e)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x146685508)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba15426845)) (.fork (leaf 0x1ea1d439865) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b264)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd5da4246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12163b272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d53a8)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x110a1f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf15db256)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb956b236)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a8c4)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xa213c2684b)) (.fork (leaf 0xfa1d42a835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ae0e264)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd85a9248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13de74282)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e61d439863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212422809) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x120890)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13365f4bc)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec578ab)) (leaf 0x1021f43685d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11562326a)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x148e8a288)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 7 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 62 [64, 54, 46] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x79072)) (.fork (leaf 0xde1ac3382f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x105145) (leaf 0x12e82c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11e88c)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12be50278)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110619430)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xde19c17827)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd159b244)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13866927e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb155b2b4)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11c63126e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe9dcc252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1468dc)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0xfa1b43282d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf55e3258)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11d80a)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2b853)) (.fork (leaf 0xee1cc33857) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10de14266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdbdb035e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x140e7a284)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e61cc31853) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xcd593242)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13f8ce)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c668cb)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe6dc638a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1021c43786d) (leaf 0x14c868))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfcdf225c)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11f88e)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12fe5827a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2dc4f897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1358ba)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12789e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x145e84506)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc1c837)) (.fork (leaf 0xea1cc32855) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1328b4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd4da2246)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5563234)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x139842)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x15369f28e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x85)) (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12c8a8)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbc5712e0)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125e44274)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c2884f)) (.fork (leaf 0xf21dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10ce12266)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12581a)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13f677282)) (leaf 0x3d03e0780e91cc32054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf61cc31833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcb58f240)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1346614c0)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba354668c5)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x116e2626c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe5dc4250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 7 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x640a813024043084)) (.fork (leaf 0xde19c2782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1021e434839) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11161b434)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xe05b924c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x144e82502)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x720dc1a833)) (.fork (leaf 0xf21d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd2d9e33a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x139e6c280)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb355f2bc)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e635270)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12a824)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x150e9a28c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc05792f0)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129e4c276)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1dc33837) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x134838)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141e7c4f6)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xda19416825)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcf597242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x10615d) (leaf 0x13766727e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8d3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11a62d26e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14ce92522)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1322240c809)) (.fork (leaf 0x1e61dc3a873) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xc758730c)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e84c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da394568a5)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe35bf24e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1448d8)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea1942a845)) (.fork (leaf 0x1ea1d439835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c264)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12263d272)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12b826)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1488e0)) (leaf 0x1101f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10ea1b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf0dda256)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a844)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xee19c2b847)) (.fork (leaf 0xfa1d432835) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10a60d418)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd7da8248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13d673282)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xda1341680d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x120810)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f27c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac568ab)) (leaf 0x1021f43d83d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e22442)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x148689510)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 40 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 62 [61, 64, 30] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x72064)) (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf95eb25a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c8c8)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e440879)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110619268)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12681c)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x142e7e284)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd0d9a244)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x137e684ce)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb0d5a2b2)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11be3026e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe95cb252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14685c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x4f01e)) (.fork (leaf 0xe21b42682d) (leaf 0x14a864))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xf4de2258)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbdd742e6)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13b846)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xea1cc2a853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10d613424)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdbdb024a)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1428d4)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61ec39833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x121892)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13f84e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c678c7)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x117e2826c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe6dc6250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11620c05803)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfc5f13e0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11f80e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12f65727a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3544e895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x2b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13583a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x12781e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x145e84286)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722d41c835)) (.fork (leaf 0xfa1d439835) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10760740c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd45a1246)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13ae6e280)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb4d62234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11fe38270)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x152e9e28e)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5)) (.fork (leaf 0xfa1b43582d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12c828)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbbd702de)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643484)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea1d432835) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xd9dac248)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13ee76282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xea1541a815)) (.fork (leaf 0xf61cc31853) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1005f93f0)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcad8e240)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13466127c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1368bc)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1288a0)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f2fc)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12d653278)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1021e434859) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11161b268)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdfdb824c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x144e82286)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622bc1882f)) (.fork (leaf 0xf21d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x105e04406)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd259d338)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1408d0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb2d5e2ba)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11de34270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xeb5cf252)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15069928c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf75e725a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12964b276)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1dc33857) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e615428)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdcdb224a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x141e7c284)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7a0d416825)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff260)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xced96242)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x136e664ca)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8d3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x1021c436851) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12f8ae)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc758723e)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0xf61cc3585b) (leaf 0x2bb))) (.fork (.fork (leaf 0xae15429843) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x144858)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xda19426845)) (.fork (leaf 0xea1cc2a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10960b414)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x121e3c272)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xeedd63aa)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148860)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xda1ac3284d) (leaf 0x149862))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf1ddc256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb9d6c236)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124e42274)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba16c2684b)) (.fork (leaf 0xea1942a835) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ae0e41a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd8daa248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13de744e6)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e61d439833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf825e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc9d8c240)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e6027c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac578ab)) (leaf 0x1021f43683d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x115623444)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c1380)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x148e8a512)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 62 [64, 54, 30] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1bc3582f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e8ac)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc2d7e23c)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c651278)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x106a0b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110e1a268)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xdf5b724c)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1438d6)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x620bc1682b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x105603262)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1386694d0)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb1d5c2b6)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x138840)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea5cd252)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 38 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0xda1942682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61cc2d853)) (.fork (leaf 0xee1cc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10de14426)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xdc5b124a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14167b284)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e61cc31833) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe260)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcdd94242)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13666527e)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac668cb)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe75c7250)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c69128a)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14620c11803)) (.fork (leaf 0x1021c437869) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf23e2)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xc658523e)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe25bd24e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x146685286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x20230440841)) (.fork (leaf 0xea1cc32835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x108e0a264)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b66f280)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1398c2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee5d5254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x153ea028e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x7)) (.fork (leaf 0x1da1b43584d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf3de0258)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbcd722e2)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x126645274)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb215c2a853)) (.fork (leaf 0xf21dc39857) (leaf 0x154878))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ce12422)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12589a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13f6774ec)) (leaf 0x1181e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61ec39863) (leaf 0x168eca592))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e6227c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668c5)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762726c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe65c5250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 7 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de1bc3384f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfbdf025c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc4581300)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13d84a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1021e42c839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x111e1c268)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b9370)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x145683286)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1d439865) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x106e06262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x123816)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a66d280)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11a804)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11ee36270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a8a4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc0d7a2f2)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a64d276)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x185703604))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1348b8)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15a29416825)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x122814)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1376674cc)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728e3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11ae2e26e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x129822)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14d69328a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15222414809)) (.fork (leaf 0xf61d439863) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf625e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc7d8830e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e8cc)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10317b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615429843) (leaf 0x114621440)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x147e88288)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbe15c27847)) (.fork (leaf 0xf21d432835) (leaf 0x152874))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x109e0c416)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x124818)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122e3e272)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12b8a6)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1566a5290)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc38a4555857a117a1a1c8210686224419f4553971a2e8a2a8cbfb04e62ff22a7cc8b0a9d145628a8c948a9f1454649451b8a36207a1bac76506ea20722a6c47508c9152e232886f08b515062ce88ad0b3d14e62e888148a6f15ac2b7859c8a47155c292434186822082290c47b02ea118228ec47b08c1146e172887d05cd0f6e61a83db186d122663f8489190114660ba84668a2f206c35a88d50d65145664782ef1921144e44b834689ff13fc409450d8c22183c12144eb8e0613aa27fc5971172166227cc7f7106113be306860b048513ae3808242829f053c40b44e98dbe1b8441844d389a6206a273c343104113963f887f51061138e34984e18d0e1b4a26fc3a910fa0eaa11fc23f103d13761e588830799136e40e828911020a12144c2891039136617784b089af174440a44d588be2092269c69309a319c435a40a1874a0eb405083d70489133e40b8103084a0512265c1030789131e41286010fce1f32262c30f061609120a4c149102d130e37186dd048d13061c38466897b1cbc25e44bf85aa0b5c120423f847e1c4425ec731048d12be24c808b037512b637a86f904850b4616982d1048112ae36b881c847f207c386823f0e2112a616182bf04810b1e16382c50481129e1478295048912766588cc086b70d6c580447d86b62bfa220c35b15f910f61ad8afa88770d6c57c42f585ea285a21cc2f5142910de17a8a12886b0bd4508443385ea283a082c1051411109e0828a0688430414502441d820a280a209c10514010be617c89ea881f0be44f4440785f2279a1ffc2f913c90ff617c89e287f30df44c443f586fa261a1f9c37d13090f9e1be898287c30cac4b3435d86ba255a1e0c35d12a90dbe1b7894887030dbc4a3432592720e04192892a876b0e0449343b3902214321bfc80d09f10d5e1ab8820859b0b341204371846e0a02062c0c510250d6e57a800115ed05160a28816865b204c060802f018d0ca63b9877504850c8e4af896100f714dc03d881e85f3277c12689e0820b27f408289fe85ef27b442f89ee85eb282c1378a0c816b158440c40b1936602c44da400b801627144d989b5040a002c1bd837d138a02d44bc89891336002c4e389a3135908164c68857131d02d64da89b312de21444b8400b876602d41be898b06f625f41b8896d06ba257410282f705f20c8c19482f5001632fc65e88ec8017002c47d42f585ea2422194c32d12250c8e194892085f30c8c49842f785ee2502102c35b129d02d61be837b06560d741b7899f134226344c7898912f225ec4b7897112d2255c4a480b5064a0be4494892b124a24641028916816b24e44998935016a0dfa1d9c9a313610e061c089150492245a1c0c2f912310dfe2c7881286fb25fc136898086f70cac1b8896a86570dec1be832b064a0be449d893d126a24a449589251232080c48b437d86de252a1bdc35d12b10dc61b8836f06b625321b8c35d12b50dbe4a1800312890d764a8824b12a50d6e17b832b127d0bde19182f7125d0c8e1948323123d0ca6196832912210cb6196835b197a32ec475435b801623e2196c2f5120d0cae17b832512590bde19182f712390c8e1948323121d0ca6194832b197632e4474432b801623da194c2f512090c9617b82f912350bde19182f712190c8e1918325197232dc4734325801623d2191c2f512050be617b890b05f20c8c65a8cb311c50c8e00588f085f30bd447f42f785ee0be465b8cb511c90be600588f285ef240417ac80f11f9002e40588ee80130024453800a85e70024452800a85df0024451800a85db0024450800a84e7002444c800a800f002443b800a800b0014420800684df001441f800684db001441e80068007001441d80068003000441c8002849b000441b80028497000441a8002849300044198002848f2044406882c848b203c405882a8487203440888288483202c4078826847f1a2c003423d8a9a001a11dc54b000d089e28c8006844b145400342238a26001a109c4eb0005081627480028407139c0014201800e139400241ff800e138c00241f7800e138400241d5800e137400241b98006136400041b78006135c00041ab8006135400041a78006134c00041918006134400041658012133c0054163899600220afc4c700110576257800882a312b4004413b8952002209bc43b0011049621b800882270dfc004411186f60022087c24d000904361258004821709240024109848e0012083c245000903d6120800481df08fc00240df847a001205fc23b000902f61008000816f07fc00040ad82260012055c1110009028e087800481430434002409f8212001204ec1070009026e0518004813302840024097813e001204ac09d0009024e04d800481230264002406f812e0012036c095000901ae049800480d30244002406780de0002031c06d00010186035800080bf01a4000405d80ce000202dc06300090166030800480af017c002405580ba0012029c05b0009014602c8004809f015c002402f80aa0012016c053000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x160208ac26f07b203e40a980e9022904ae40a812b10b604b222fc82508c6225c22f40a584da029222dc45b10491196232882485c30b8440f466d800219b2369c6d31039132617984c886930d244104347868e20821a2c3451041190632088188e1f1c3c40f42078002081a28fc711103d000e001851e84e709cc3b346bd8d7a206a35dc6bb10351b6e36d881c8db31b6440e46d58daa20721c1c24d01b90b8e171881e85cb0b9440f42e985d2207a173c273070509d6173881e80e3092c038424984ea206a018c2490061052e0a58816849f0014127477b84de04520a3c147102d04c609888148ef304ac40a406580060192093c127102907f60968814825f04bc40a4007800e07f2141c283103909f613e881a84f709ec40d427784ee206a35ac6b510351db617988068d731ae440d428b85162072140c28110391d963e888248e731f2c41245a18fa620922cfc7cf104916763e688248187030c40940c18182204a22ec45d1049166e2ce88128b33092c29245978b42204a266c5971025101e2cf881287e7166440943e38b36204a1eec00909990dbe1ee83e3105d0816203820513a6268c4e489cb13aa16b44da89b9134e0dbc4c680b5131d081639c83f3136a26cc4d189a7040a0dba3b1c819118a1902094c12910291d86250810305ed1d6605480a704811d3e32285350af91d3640b80f702a6053a3a1c81303e6010406045eb949a17ac527474187220902063c0c710251bae375893687e70fcc4de447988f2321239dc47919051ce61f989be86470c8c4b1468f8d1e25ca39bc08d0e6307cc0dd46b78d6e206a397cc5f085e318238ac67b0e290a5e5b4829716d51a2e12582c30d15188e54e8623153d1ca65dd87331779189654e8625153d1c8619682448e270014122470d95b607ec56c470b95562ab454e8a9f152221d454446fb96d21b945b546f38e7a20c213cc27910350f3e11b83ce8de3040c1e64681894202140dd4663838606ec1e6806d0c09142602485091025197e40f84c50bab207c15c835105d117362618681048d05360a68816867f0d14443833e8b0b086c24383a48acf085c1eb83a88a9712840dd44fb8f9e1bdc40f44b18392070a1fac429023610121f0c5cd0baa090a1bec80309f507ee40c837d03f6197c40b437d8cc6204a1bdc5490b2d0cae2a58824850f0a1c40e42f98bc2178c12142f7885a18e217ac3d509bd0a9e40d86950f4e1af2065c813018a213c0654105861a0c2441740b196d20a9c5b540af85de214c17884b080170bdc37882f5020a0d744fd82f907ea0f84005832b06f60df44ed89c913ba26344d180af131e272c2b38960815f259c4bd80b1131e26344e589c912de25c40578585102502c64c48977130e26744d680b113810f861f08997134626aa1fac9a307ea26b44e1800b13b91bc62f28a2285ef28dc51a86f1144a0bdc51346f186ba27dc2138439081f1794510435d881e1bc41f989c306ba0fd44d746f193b20fcc4de89b3136a275c4e5885913910fce1ae89a313550dbe192899286bb0c941f08998864b0fcc37886f306ba0dbc37583248de70c8c4b246f18d1e25d2375c6f10dd6204c499850912691bc640e86f10dd6204c49a850712651bc640b8935009a24ca375c933009224d236ecae7000e2ba236bcb21000a2c8a359cb2f0d662cbc598825d10411ace40d86b3165e20841338b308d67207434c8b308d4f1a9c4098bf106f22fba353cbef06ea2fc2244cc550832315a23cc489190211e463f448989122092352cca105e6328a1fccca9001232aa1fac3e1133a0fe4347837b12f10f861fa86a506460f82352c68f12ed179650c85e510311a8e58a823916251a8607c815302991a4640b8157007a0522347c96f011e25c22d9c9c9139616cc2d782468d1b2d8c5bb8b7916d22dac5ae888d16a51a2e03b80708d1320943f185f90fa11a0633b86bc8cff000412b820f040d19ae37f852b0a490ad615a86e510350ade40f82b711b61c4a15bc70b103d0ab615b82ad0489199e2508667013b0274334c0850489199e07d85ee8ccb2eec5de85730e86207a327c8250f96236c3e842cd85920b32324c06900da067a31dc8c70f3d1186230882481df0bec07783008c7308dc1e246378ed61db41214043903a0dcc02182808ba7174c40c423b9026166c11d86358b4e091a317c17102e60902316c64903da205230cc84b034518560e580e70349184e0b9807080971a7c35082428093012c02488168c1710241c783a48c0b0f5c1ec82448bf72074143828b108e0dd4409415d8de21bcc1234151800a05740a8824e8be7207c38888d10e2508ee409859b0476165a2f8c70d103d17be0e581c2813b06ec0e0809d0bdb0734122441988321ebc40d45c781d2137a2e2c3d901d20ea22e1c3d901d20eaa2dbc22f07ae142e1e788650791012e025850b1039146624c85188b6b16d42db88308b8314ac2bc448998fe320424487e9103d1636211858c8b7b206432c86090c8116ee2e488188b73121c170457190c6052a019c0330ae220522d8c5590c810a16142881c8b1f294c53441d1953a074454f458d846e0a322b5c56f0ad614dc45785a08193032440945878e2a207a2a6c3870a9913e63f984f88b07205c0a78865029115d627486b685db31a41768c6a8ae72eec1888bbc8ae3174440c4561848e)) (q (ReplayFast.packedGroup 6 0x30941ed880b185a30fc45e48d79606088458248d59606087c58248b987aa22e2468c81b0cf60a9a467cbb3179123165e48bda824b04944174685903a130c12386850db522fe62f843118c122f641186a70a2a1e64207854f087122e61e9882e8c431884123488990420d144448340916f1adc46686b8916314b42cc459787a6107c1e645618a521662299c597116e0f8a11fc81f047e12f42998560915f11ec22e48ad8a8a1662326c74b09e614d432685788ddb128408187368dd31bb43748830843b087c10e881e914f1eec3d0879e838306fc43181c0914b21f40a648a384721cac17d47a38f761e8c3cf4779902a1de442e81308d07207c10c830b05d1148641284990a4118b631686408cdf072c07b87408baf17642eb82428b9f19bc341866c8b97173c2e5824291430e2c1c482408eef0904317889287431ddc1d088249133038407f83829127038408b83829123073404281be910f08bc42345cd8b9a206a441c2410c5e03722e9c11b0ba62052440c1fb0c8121fe40a8157006e04aa3a0c1c310a607122b8c8170ae205221c7c38f0e8121f60f781f5105d21de07684170436161444d83a290e708d4103454d8a9a2092437c0e9025d1486290882490bf05fc0be82408493206c01a824890b3054c0ab84c490af03f41c14851873e0e74120484f902a105c0768127824e219c094484782a6055c12242499036086c20b8248908311d4233483f83da16f241ec815006e055c0fe483b904a1f843b4859c9073158c2cc477184d209ac120476f8ede1dc412148378ede19f6343866c843f087c33e881a906b2f245e58573175e2e445cd4833982e30aa21bcc0b17ce10da416cbc117a520ae3328bb090532e5c5d84827972e2eaa402cb6f17091e361da8b588f132d0c5ac46dd96862d7a359c6dd0d651e1e5518ab88f0b2a8c55f47838a222a323c0ca7915191c3653c8a92893b127453443fd87fa2912379ca2b14891bae1fe8a3e8daf28ac51f46a58d461e345ea46a38d1e1e245e1468f8cca1e1c5d646658cca1e145cc466588761e0c5c3443b87fe1c345b843ff876a1b5c5ad43b58cca0ed41ff843b161519963518b44876b184c1da878115a1184e2f286f31575179629186eb1549148e28886a5151d1446288868f14f5144624e866514d5127621985e514a910ce1fe843314810ff620983fd145911e638185290496180c2a2852286f320142884325864a26e41bc861313a1104e1928413093a26ea176c2ed08f11e3e3c784788f3b0bb43ce48238f1e1e72408cc331889203e6188c44901b30cc621480b9862310a404cc111845201e6088c2090072f7c220480197722f3a3ffcbb7179d1ff65dc8bcc8ff72edc5e647f1971a2e923f4cb8f17451f965b28b7a8fbf2d9c5bd47d196ca2df23e7cb6716f91f3621a8b4e86b72b141ad47cb958e0d6a3e2ca9b155d1f0e54c8aae8f732a6c55847b794e22a123d8ca73150d002e0058a608f5f002c52f43258f5e0c944ca47af932226a21fccc9907f110e664b83f8884f326464e440f992e3272102c20514910e061028a46801708140058a4a86bb0e0451742058f5e103c21c8427040a0d744fc47af870228ca3d4c38114610fe664d83f88a2b323428a447998fa11e23cecc7b08f11cee63c873a8f3331dc39d42ed98a60bb23c7cc5105d916c662785b08d4f31342d8447d989211f2220cbed088110f65f5843c8aa32fa42a886a717e915462a88c008f1b2efc3c4cba90f0f2e543c2cb830f072db4386cb570daf1a8c5a04435962210d2210cb0f08411076586841c8d672c241ff46a388761acc36b8b070d462c5a36bc6d716491ace3598b3286b72b5c1ad43e795aa0f9a1e0cad307811b7656783b488771e0421d86dd159a1c3456e46dd8dba2baa3c0cab70de72a84375ca8b0d4b29dc347ca670ccb29442f2ca3d08670ff45144413939e0de21fec6130bca10cc20989f1139a0ff22f2c5e51435184e4db849d93222692191c92506451226491832287f312241fc86a5194d0fe61fc8cae8913127424486a5194912261fc8cac85db0bb4633848918b90bb61768c708b6316c4632848918b516c61768c6e88fb11f4631848918b111f61768c6c888311043538bf888831544602443d887a1a9c5fb443d8aa2300a21bc4370d4e2fca21bc55117fd10d621a84370d462c7a21bc6d7165910d63598b3a8843108421a86a3163910d636b8b2a88431acc59c441d883a10843518b1a88431b5c594441d8d662cda1ffc3ff083a1a8c58c441d8dae2c9a1ffc6b316690d6e1ad83ff0e1a2b921ffc6dd15e50f9e23e83e70e1a2b8a1f3c6dd15e10f0622083c10e1a2b821e0c6dd15dd0ed621e83b50e1a2b7a1dac6dd15d90e061c08437040a27d421043818bca287a1bcc379086a10741ff89f286f3179450e432387ce1a3c19183c107020ed4375437586ea0de440944fb88ee122c24384fa849b07ec2d840878496021c30940dd849a048407e80dc8a4f2eec5de86650de5149612585270a491dfe41082cf06d20cfa179c2f3100d0f3e24a83ce8cd709341c580e301b91866125866a8aaf092c2ab866a8c2b072c07386190c29171e1ec85c68bdf03dc2f74009801220222b5c56b102517062ae85c08efb092c29145378a6e204a3b3c9cb0b5a2722388c30111060c0a231c305109e0bfa096c57b1166) (q (ReplayFast.packedGroup 6 0x26be1cc839b048126b62ff859c8d7713c435d49ab87321d424d4cbdb0879131e4128775098d17e62fc8824923b1da43f085a08bf31bdc3f385f9123925fe37b83290fce17e44bf484587260e5412040c99026031c42280c88e5f1cbc40342a5967e2d1a150c2a1054a20ba283c433093a163c47c8a38809b01342838816934f01a403681a0934b2f144d0c95b17ae1542068c0d10b5a204a4cfc095013606824cec091012e0682454c57d115215fa4cdc9cb1392034449e8812933302444cc48c59766231421e42a596d20a945b542b18c6e19d433642a196d62da415082b1111b207437d881a856b2da44468b6a854b0ad4152881c905b20b421b4999812e067a329c8190ca6190c32048b18d2a10643cf4699902a04c4421812e8bef17dc2a3856084cf12b4458425d84ce097440e86991035265e0858244932b067404981a2926b2a44553468d8d1a24d2350c6a1102d264e04c87108bdb072c2f64991858211ec23343cd878a03d41e642c5904a125c0ba845e84a30b1410682510ea115062a0881290f30e6443946318c4e18a41234277953a18c454f416d903609e443c827682d705ac0b6882e93170224038498992b230724c3c87905c9261621283c4930710941e649818c1225fe3fc87d492fb172c40c497b8c8a14d42bc497192e2205a4bcc0ff078925de40b803d03e2053a426c1c3109a06fa4bac817029621140a6421d843a19d4170497380aa00b40a54137822604dc4174971807a25be0f9814492db016402981fc92d71d8c32081fb029d25a604680c292cf03a41ec83ae92cb031403580c082df2d4c40e8b7316ea1bec59f878882d32934527816902de09124b1c37312c3023417d46358b4a18d245ac81307c622d42034509821e0912026c04d0a122072496cc251016208c28a8c2d187e1a9c3cc854f1259257e1eb8217074524be04b80910335242623b89089233205c07c8153029522f613782468e931d243a988309167207c3f389189007087440d4697843e1a5c336470f903e22cc387435d81e228ec40b8815144e23e41ae8a4314ad122624488bc8f1f12243c7472f925e200a21bc72f125e10da23ec48908f9154649785508f5303c43d446b391aa1aca1dac0f111aa0c8c1da8b5e883b235420e442191aa10823e6c8d50f990e06078838092bb03c41ae43fd864603c41fe420581e20812332c32311aa03c43328baa87ff03c446a832307fd1e3619180f111aa1e323c1c0f106461e0a291c0f10646148a347c32311aa03c4347443b864603c446a843b17091bae19180f10dd5184e07883230c25179619180f10bca2ae224ec0f106461272219c0f1064610ca209c0f10646104a192c0f106460c92288c0f10646144454947b780161eda3d8c00b0f6120ae07888d5064620aa411c48910450bb624482ec8f3b12243ce45b1891216c2353c4890d4d20263978808900f1cbc403443d925e10f2220c92f17c211024adc72f181925663978c0e92af15742af824284431d4c3b6421f843e088440f49558aba157c194495382020e0a4a8c241059a253e11a82fa929b09143028219074d252e0948055025d252640f821b06a20ae417049478206070a4a2c81f0486250c33885f08f43074455546338f421e9441846318c6618c412348cd8e1e233428f49438dfa1bfc121431d903e0ae4262851a862b0c5418e882e9283095c12d8240927f209430487f90e710cfe19f8820927b272c2d689c88ab726342ad898e9203207c5c98573120124ee25081030379230640c88c10b790a4e19180f10866163c24e85eb14750a461488293105d24e6253822d051524de081814c926b2d5440e8b7716f224ce14b8b5d12632cf45a3492b96e62dd414b8b3d0f11235e28a87990a9e24b234bc6930d2e090a3d7c7a70f3d002e07887af11ae28e445f892b0015235e1c0800a917f23e4512472f980e0e8460440f193da03c44f744898e5e207463088bf0f550c8e46b832309ea122246bc81511ae0c8c27b848891af206c24480390645235646a881f11ad24be5f2835917c524b664f83f892570d7410249298bd6289a493c23708460f12492c825092a1532437c15310dd248e047854905fd10c621884250f3d2486117830b08c5247e11b83650609247641287f90b3d246e2d485ab1061246640f821f0a6a17c2459c8b30b0d08ee40982470a0208ea29fc8130b4a14fc2cd4917806600ec0184915884a10123bec5430ef91eae3df88168eab1e6c39c46db903a1d5440b81030db21b6c284843102890bce3d582f28eab20743df85050da51d46119820686b31d443aa835910351d463a8881e922700d401844ff9026152427f49118c0a1372487c3c5079a08bc486c0ab048919e640d84c3048e19e435e490b853a0912484c49708cd00263fa8008920f0f6c61f4905985230ea0b3ca4d02ce293a481c0f907b21372313ca9d0c4e2a7a480cb9b175e2f12192c9a3064923fe5b988fd968e2d7247dc79b0b391e2e61a878b186d23e6526815b149d23de5dd83211779129625284970b3d23d6409808d018123ce25184950b3d23c653a8a7c91df11dc23348ed8ee6239a314ca9d0c522a7a475c0ed075500263de800891d308d41e248e78ce219b2472c431102d238e24883d50791237e132825f0481234e40e86d511a612aa46dc5010da9236601e8146917b) (ReplayFast.packedGroup 6 0x1e662b98b908d471e642a7455189161f841d24507943625641ed8c470e1a1e0455387e8886f28644c68506886b256450c898d0aa10c8e4ac898d143210d2078c959131a2864472843711aa0c8c07886a317a524b650d892c852728644c682928913286c244480592b220121daca19131a23941da47f192b21fc22a9c9590aa50ff64c683fc8ccb25644c68a1911ca19923c6c98d14321e323c1c98d14321e0a291c98d1432148a347c95914322634472868e8dd726343754613931a286430945e5931a28642f2449d931a286424e4433931a10ca192c98d0649163e50c858e8a2328644c685108f6f28643db400b9432002c5388a869057256450c898d11ca20aa28aca1b0a29153e50d854e945725645c44a29943229ba438ca1914d9201e4ac8b8a8c432084476882f06be0d221d4c3a90c42201a42ac48b08ee1672310c3bb1121162e0f48155025d123e0768477075d11a62c4858b0da511964128469091e119222ec82508ca21c422e4341868221541a4461f8c3e188221dc0b50c8100c601a8030827703b423b83a4824b0ea409283a502760ea21ffca1912b226341ff8805143a10ea46bca1b0f3a235a4c2c3a11229028e40a80e70d32028c0d1449b89422612248c4910936269a3c2c7850781288e41287e3135901660568244805f00bc02c85829443040c3a04a1f8ed21eba0cec0ed033928765a982b516a9286e64384a319111ec650c8a6f0f611c2e54b870a83cf15f4455858083c7079c0f182448bbf177c08e881690af038c42b4a1994c605dc53247a195122a543d04461904a0b2c24c845b904a118422d4861875a21841d4438d89320e3250bc369102528564c48c2c89eb1e1c359403989ea00e440a409f813e02b43a04935904e20b2181c30310a60c12445ca7503a229f449a434590420d1c44583449427211c07481fc8e6f126439b40dd81ca03724c7c98d102626cc49e8432838b17b40e24413882626364c680b5131d276e53f8a9113b528463288b6091d710244754a0f8d361a741214a0d848223be04582fa871b0e3425d889d859623ba230c89d08c1077e25381df0521282e075819e8827104c192893d136925e6428823712f1282601b804f03f9281e10b856710c20eb24fdc57f0afa22a401c81ed025123b61a788ec917b020c4fd473f86361cfc45e4a05848a08640504961894225824b1c2370942258a501c30f01061c42500c3750da90ab65b482ad16d527fe046888e93fb0f045538abc8fd31e143c383c10d661f045a487df0d1a1fa24fdc3210e2127e6051824493ef0af44d5488f85f6223c17e49f5806a09024f9c901134126ae26289210602020c12247e997161fa45cf87fb17661cbc5e489ab125927c607183a4812b0b8404a82e893db207c29a89ec8aa323942a880f111aa0c8c3518bd8878323941e0443591ca10d2359c8e50d650f9e47283e68f9723943e5435b91ca0d6a1ffc8e507fd1e36472878c8877239421d49ef890e03b444dc3a311360e924f6c81f0fce17c24f5c7d7123509d640f8245098a085413a48bd917a09124f4c8a10c0a137a018c0a9008200c24f3c46b08e2269a4f2c237079e027c1e2406180c2018c0dd49e382060f42033c06100ce0bea4f0c30500de0bea4efc49509461d921a5c35105720d2a4eec74b09e615e2346cb630d1923c607583d907550fae555870b0c4623c20cec48703390fa61f483eb04891bbe5b486ef16d5276e0e88aa688e711cc264490b96d22dac058890a930b040c4c249d9839e072441749d7885e159229ec53d0a4905765b4815d16d5275640e842d008e0a024e9c42d103927462168564939f02341b482fa91cb2b2c0f68ac8840b2394102886b148508161028a5a90d729345278a3b10d628e24accb8112b22dfa4e6c5591025271e0b8839b12a527162ed8818938721b40cd49c18d0e140c12142298452081a2b2c4970995158e2b185650485269e0ac8155105d267e2958598933b09142f68079133a267c4d380a49187230c3cf49bf90260da419649bd85ee10b411b889b078d26ae4d489889197208415c83651042094c465495b8cb215642cd404d978a2f1c3948ba7104d0126026804910252566167882091db0d5441748cb86a20d22425c943056106960d1884b034921d624585a08f8b207c13a884b05d11ee63f085a08af71f143dc8a9d153e2a5443a8a88847b15ec11e8578914b122c3f082c48b4320942ce88cb0b41156e40989b30ab60c92404c817061a0c2442c88a48e43204c166836901de1c82403c3a9025e04a402a860488831104404441d8882201a1e0c3c108390e061c08a5a91cb081452e480992b22022466c959183d1a962a88bc117b110d621b88d5064603c435244218842235421a8b508f8310845a6465188422d2a2a8c55112b510f65ee843c885f10bc40e87c111c907b60f6865110290ac60db82b084cf06ac133480383721dcc0258697100619b2437c2cb104102f64378814816f02f405b82d9060922de34d88ec87c7156432a85a907c5228e25188a2906f1c0441b452d8bfa14b441c4899822e2262378c4970de1098613089aa84a30e74128475d919a207a004c75d001119fe45b881a821b0e2416482350cfd037e06f810d078d1bce3d486f285770aec18349bb9026020406349b98cf61e9c35a49b78fce167a4d8c7f90b3d)))) (q (q (ReplayFast.packedGroup 6 0x154c0c181771122216c30283c107462d1c241847f0d1a2d7415082d2826b204c1b4813485e3204c0868369026b205407685db0bbe205c20f8865085621fc2c581350dda05dc0c1413581da0ef44128609150a04d42e28861074a09141dc848301060c5417e42d3900e29da0c1c81501da0ef409e8135074217141d282d3048a060c4484113904a1824089423b815e31cc41289d310322cfc40d8a2712ba081451487b1102a20ec3dc823b02ee12842ff8a890bb6177c40989b30ab629d40e887c3102e28ec1ae8ab3150210b443288f910fe1b5c438835b16a622442c787a111161f343c08ac1157a1e1c1f383c10d6619445a387890dba2d843468b750f9e201c51587f105e224f45e88ba1174e2ecc40088351352110440a88f9167e289c623892d134623341ff8a5e85e330d41f48c3685a7205407683bd02520ea401a862e847720ec3dc81770bb61bb440b413d81da20942ce88550aa20ec41d141358ace0f5c1d088550745044e41d882514da2a1419485510b3902be40a881b13a620841aa8819085e04ec05785db06ba21c451d85e30bbe2a2c216881d0856219420f8495188e044c1af847300021dac2e7867505621e7c4538c250f4a04d459f8a2712ba08143d88a29150615ec40a88f906d2156c36b858f14fe1c2c3e587cd17a2204c2ac893d13660dd4165881b10fe10b45a9881d027612545d3865904760754137878b0c4e271c5598ac107ce19445b087cf11ae29d43868aa7157a0f045a3868d16ba201c3f887fb100a1acc3c389a30a4504d60ba89d903822884178808b026a21f4095846d09b200d41d887768227208440c881513a604ec05785e30bbe2a2c43284951036044c40a85e30bbe04ec09e82b10472205440d887f059612544f0848e827b206c40a85df10fe125417c8a6d02ea22442474113902604f400082b104720b4c0898031151e13f4120413d827a17842ef886505f2255c12581130c0d235e2fa86450c8120164e3823910262d4c40e8ba70f1205bc5158ba1176620d44d484411016201449184c517222e6c5d78bc5134223346168c3f0d4e235c63a87e114a9201640986590ab22e9c4ad84cd0b5616a43618b6b100a01344d088cd185a30fc35388d718ea1f8427c86090fa9295638783210e7d11ce1b488130ab20d7c2f1842b083e125417c8a6d02ea27640e08a21011e0bc443e899f08da136428683b108bd04f60ba86ec8227219412d8941151e13f2057ca8b085a20742158865083e12544e988191036205412e869f10420b2c546836906be204c549817506aa044c4ec808b144204d443e846d015e0ec44398777027a29521aac4b306aa11ca549ca6d05f12a3e24a83bf05a62142546c81513a60974545842d103a208440d88190d3e219424a85df0bc20be443f89570c0e05d4448848e8c0f092c24a8a6d0c0e204c4cf8031011e214427e8950951720642ed8816891f0e1c302848e93a7206c40a8416932f274c40b4113822606fc1af89d8929f125412082d1129d016e4f0805b132d295e52b8870950f25044394a0d859a2832542c3a10762168424583a2877b0ef41db88608f7320943b487b882770e1c09d42d385a629ba53dc0e112a5155623d855491df0b4c4774a79882e123a53bc6690a772dcc51545258a761492154c2a913b129ce36b858e94e305e40bd824084bb09744104a6f81120bea2e6c74b0b9929b6303877c94d721b40de4a6986d21d6419f485b95662af20d0c19f10b60682533c58f14fd29963d7879f08320e92089c81b03820c040e481cf13b223b4089823094c7163c3c0422b857213141154a6197762ef447b873e94bf01344d04a5d88fa296e39d854e8e8b2d245ae473f8e8a1cfa14ecb69053a2daa29fc53f145526363f0898c94ab00d40954a498bb62062334cba717422922115c305060208ac3344a538fc21f52528cabd078101ce03980708a130c144f085089497268c40989b3127a1e0a524cbb3100220d439789a9101626246168c3f11ff1a9c46b457f81b620ba13dc1fb026a07c4316882f0262036c27b857e846309ec40d4057902a055c02b812a840f08c4103484393c2129a239c1eb08e509f647f8a2a84f709f4421827a908b11dc0768417108a0e92309c6130d65291e20b813a8f33029c04480c08d6f106409d45cd89861732278c4f10d6d01365ce8baf009a1e645e24a4582fa215a27ec17911250de61bc84fc9483090c51fc5450a591e363c683ff100a0a5c59e4a3d8f1220124d6c8250fce26b251bc5d1103119be409875f0a92166a078c0f10d1e2e9c394882c813b19bc04e4a35810209121c1c0e5070528ce3ec859e94632da43748b6a945b181c516492b947224ac40b4227844e15f247fcb55103a206c59f829711fd28be025867c945b151c4cf423b86ea0da411d492b8dd624aa273c35909cd19f633a876b0cf9286e33a867c943316c446b46b58e9619ec35a48398a56151441c49c791ee09145dd831b177924ae2c78929086d14fe5aa881d16922d74495423b8a7e08ea3bec52b0ef9263633d85f0928b03844e348af83da191c05141e3953a078c54f48a985960caa33fc825058222ba2e6c67f09e2173207dc0fb0ef5154607685508c0722a42bf84f7025118063008603128925663c6880491cb2eec18b8bbc8aef08942bb48d58dce091a3f4c82d01e2) (q (ReplayFast.packedGroup 6 0x206c1a78347022208c242bc819103a10b42ed881690872064013884b10362054402885710861a7c17c48579032207421685db102d212e2ae8a2c9087178433e82f912ae28b2403c38714f211dc1db845e900b0e1c5234751919a30b41ed8c3f102223fa16ac2d50ea10d5e1ab88209007004c00789788f97069c0dc884a88431f2c210435b86b610823e6c7cb0f9914561ad87cc884f1454213440f8a2a103a3f8c8070fe11f0e4038ba08f63201c5cf4381870228a2102c20514510f9e56183e68f4b296443847998596060a3c9ca69104117362e6881a8c032324300478b82e229ea3c3c98d103d1cfe3cc88128aab1554412473b91ae206237ac6f514351cde50488148b17162c40a438d82ea0e3235bc95b10251ace18784a105720d940428237060d0ac60d382b084cf06441334697836e200a296c1b703721a5a20dc3850236102448a43958a5a20620edc39503b50d5620d835486830d04410468d8dfa22da1f1c3e31025013602689008b8b1714359403184b600c2043c077010d19a61658a688cab05f40bf894080e701f403945e58232045c12043f18bca1aca018c11900610fbe1f883ef0489029603c80a48a2705d40c681c289cf06ec03681c286af0d5c28984e68c6f2a9c3c2423b8476276a154c2a90bd9181e24c809c8b9f163c38645c58f0607443c3457f9876156e35383b086bb0d74438454f96ea28aa1dec7a70bc2178c50783bc8a5b156432c88d68a4b12541658813139e08d41b4808d0e6e05f40bf87590e862542283c825065226b2244c989091113f61d08387135908ee11d8aa68963205c51d88f907fd016e02d83048957208415c8351068d120e4a0891288c708bc231447f846e210a1f4c36901760bea1e0c9cb01ae27221d9c7690f5d0ec6176847d0a2a1cec213854f07f10eb61af882e87470eb442e83a682d705ac12243398caa1902196c23904de130c25542f19392036606c857e856b178417c8a0f11cd09ee137890a8477188c544413d827a1aca0edc1171489075e54e8a9f04ee076c0eb8712844f23346164183816a156450b833e82df01241d9413d94c61e1a092cb6916d61bbc46a40cd844e15e2057ca27102a205c51d88f914e500a651582b502dd009e0578819047611cc1ed8c15102a033441081d1144e257410287b115121f0c51485db0bbe178c40b8a3b06ba10b447c8871103a2d4c54187a10df61f2c5598ac107ce10843f281250ee60ca4612850d004e05d44368c730052219440a8417021a21fc0c14029967a19445b08b77100e1fc401486fb12ba08145148a830f422b041f3865116c22ddc4038a89188e2f443348a2b16e62d745a383c1157a276c445858f0a5a1b5c047832d0ab500a6409808d0659009e40c823b0bc604943b9850d04f602bc23985db102e033425085b7184a0ca4216881d0df62d4c0e88a2712ba08143d88a890f8628a41ae887115061e843e58ab315820f9c21087e5102a03b42e28607085623e4432841f147617842ef83db182a20845d38c4710ae1bb409a88911026156c41788470ac61b5c1af88e517a2163c4ed8abd07821f045b08b77100e1fc43fd872f05e20ee430282d317220e8c1af824b10ca20540768339067a0cec4398241004e00a409e813086730ec419c891705990ec625083b905f6023c2ab43a3973e2ecc5e489a9131224b444e8c7285e303b460a8861074e105c23b8b3d18e62d1c178432d83e624ea178c66903df2d7429d413d83da25aa092c815015e206411d847304f6181c2ed8817085a207434a842b10ca178c2ef80ed019a2084250842f03de22c4430813d0b1604941dc83d702ee14341af8857112200043028847141a00cc095427b819a0744513895d040a1ec454487c3145220642ed835d10e22a0c3d087cb015e205c216881d0df610ac40a88f9083e28ec2ef823b08e603b460a8ba7085e0e841d88387135a22c41d18c7314ea222c4f7813d0b16120c23f8a7d15862e440bb882f07ce1bb455988e50842156c36b8bd10b1e141a11dc821104a0e1c1628476819b20642ed8815102e0fa430485e3085e02bc23980ed09fa10b440e869504760ca441084a10b6e1e4c2158865083e177c30385c50e96255425882a10a56267c29282cb112a204c178808f0b9a09bc06682c90eb205c444940cd9026032413d832d048a03342e7460781da105424183a48b9f033c41745c588fe0f541d344fd885e0e841c38a851162176c4cb42f1902a105c17844ef83a22a9a258c5e309421dcc17c87930bbe176c30489550542285c2db8525085a207434a8865083e03b4150852b133e204c04782fb0e220ee443083a7082e1054245847f090e17343ae81d5117a0c5c39f884712ee20ba239c42f0ed21ebc2ed8695132d08ee0f7823a87d320941c38477058a20821dec6370f3d0ea61b48a6e862b2eec5de8317063e20ba17ec825092a22a2169c2b9020a0c12150c77309de1df4194423b90ea29920f7c7af0d6e1e7a09ac1ef0961044e56083e6815f206c40c89d3015e208411d810d026a20544e9823b13de2e4440d8821021a03b41ed8c25077a30540578c7310322cfc513895d040a28a43d88c470bb6177c2f1881714760d7441e842d10ca23e4215858b10e22d4c4d18a83082615ec5e886d70b1e29fc38587cb0f9a044c54489db15860f9c3288b610f9e) (ReplayFast.packedGroup 6 0x191c457831e921b252c4864a1b85f22062502c03f029122ae17c881889bf0e1445c84de899312d4264422980f2067a0cdc0790335082e10582288d7322ac35c46898eca1a242458a048e771cec40c4a0982ea04d2027c14d009e0512433c867028d27b603c830f05c923be477882485072074216804705062752477c8ef11c224fa254c4a910412796639858e93b708b44e849d980f20682400cbb510021cbc405882307f21a8c3538c3f185a26244d485731791274e51c8817102a28942f58a728d7f1b0435f49cb8976208246ac4cf029a013c4874209841208a2050c245042e0282454c23b14a111f652d883311aa11f2159cbc713410aae0e588a883bf072c0e681df05560acc122499f80f2267c0d04299853227624e4c817023610944908691136f205c423824501f225d20e3c10303e6071a4d8c84702990c7e43f824482d70c7c0b5488582a603dc0a6450982a6055c423822f0a11177608d85dd102d182e40b811b085224120d1c1e9034516ee076860a860316ec4124283910a0a0a04cc09900d60c024c3c81f130e0b8a4cfc81f0136261c4cb43eb94fa1e8454b83ea932f026c04982e2932312841834961859a25824c6c60501f709142f680fa931710643d6812e92f70d944bcc23713c125de40980830e22026406145098a12142a4b5c157005a04aa11dc4130f52290c52b8a7f0a2208ec2364399846a0e6424d495b846a25824a3c759010d25162fe8598925b205c0a683cd108d01fe31785ed00fd1aee37186ba87e32a241f848078432211a2c9c74b0b810b1e1c2860511d505a659e880682cf0034163807700e105865268a4f02d220542f5881702ce0582060c08f0b260302094c81503da03b4094491d8c121ce2482c157007e15c2179c64b0fb60bca069c8a10a1503164098605117200f40f880d301891d4653a8a8903a219922c7cc250ea111b620987a91486295c36b858f08da29d429181d10f0917d650782b1048516c62d888b68b77125c26a40eb81d60f641d34575904a1f842ba454b8206152a2bac76f0b390d1e40d86950ae90a36022828c859302240dd429f8a1a1672103c2c9040d0a56045887483bb0a3c14a81dc853b26245e28c2d134230fc60c834683c708b41e3407f80fe07020f0c5ed053e27620eec1e103b902c629d85f5053a02c40f184f487e716ec51d423f8fce08fa06ec17101b902ae20388bb07e5016e055805a91ff1d2c279851691df209430489b082c3058412240bf821202fa142c03f050902fe05f83c691cf20942ff89b691af247441248d587b630ea464c245094e00fc14648bd83e6133a45bcc2507b624123e8c4ad1481079609187d083c307940f08244915303dc0e348a58bda071a44ec1f310e905e60bc8898912b12544f24107820e17b2445c049008e133243ac497020606ea439c497128d0fd620683f486f719641bd4871824205e407f83829007125440147d182420902377c769130118c65a9881d0fca1f445b48b6b0dde2d8437386510c620bc655383e681af272c4e480d705e12176543824087df0c941ca89b485e3266c1f782f08c671dcc17c45bf8ca218ca1bcc37902dd10e60ea85bf0871216e3d386950f3d19fe2af867e8e77156439d485796ee1fc21d9c6950765213627a8623055d1fa633287e8908720941c3849509a920e637d8b3e840f097c1034807903a2d4c37d8a3c900b255c39d47c990361d2c27685168b9b206c34a85cc8ed720745aa829703dd12a6254851c85ab097c16a474380e609021d7c40901da121c1d744278e9627b21fcc42707f1150e2a184cc863705d44c842f185e2272a0b5c31b02d510f65e2843c8c3f013421e46178f822d8213dc27b02b90b46168898a823f047c4a245f596aa20745a4834f16ba2cf414b853a887317d430f8616881f103c21c4731893223ba2f8c52b0be119fe3a584ed12f50c8633f889f06411bd63b586f48cfb0c9436b463396c216a65bb87b08b370b0428ec35106810fee5e8882c86430b0428e431789ea1b7213bc53b0a9e1bbc3c4827709e905ae190831702d504461fd81108aff306c6148c410d4e0bb421383f914b611f461d83da89df2cf41a7448d857a0414180446d94ea29f438684ee87771a1c34643b7976a2f221d8c7590e850d3e36e853b0a9e1bec5aa8788868f30a42bf433d98760ec2154c38708ee0b12088c82105520e1c0888819085e009c40a813b08ee0e8c1db83bb067a206421685db102d0cf640e88b10bc6176c40b833d10960ca4162433d82ea0b1419489550f92267c41c808f0e62204a154c11105522062157ca750a46074427a42a990421d2c33d8473085e0ef42958387058a229423d85f082c71234236845e8223044440c80b51036009c0b18815100a178c2ed8817085a107c40e8821028612cc19e8333036e212c118849702ea077c0e0808f133e143440341df93b20abc15441dd83be077414841438bc228bc17c41119086125c41088970966206c40c802702c62054402817510ae04442ed88188223205c432841f026a17842f185df068e04440a189d9105e1da40e0884d03860bbc047881303f61d7c2ac80090b3616a42d5863308621a7c025850d133d0d1e12e825b04ae19f417c824b10a21dda0a1c49710ca05d409a841f103604444ec882f0382070c2368143058a244c04588508223))) (q (ReplayFast.packedGroup 6 0x210a374c0150dd121160bd8a710dd3083c422460d8c1a1df235dc74b0d7516e640f80770b71132613489470ee1121624281eb06a61322202c259097610120b6c6e909d205b224dc2390935006e08d8023003e006c21289b6924f26bc49340c790260da406349bb898a09141178304837b204c4dd808103792a1641286f711cd22760188240817310bc3df881703e6227408180b9130b219c0a2429b85360a621b8c81d06ca0dc22d1c77307c1154628285a28a3f046c4c284088593128c3fc82c8856f207c15b851f043e1542519c7f31465275640e836d13a917ae40b8a390bd6158a4fbc3eb022521ce25184490e7116ae2d5875b080d10de21b8780905f21cc40b45658c86192c41840f5902e1bc42b280f500d91f7e20b85d1102905e61cf81788f9f1f3c3ef8a1d16c11b5e24a89f68cf3104c36b45a38ebe168a314c1031125189e25984b7105d13c640d86270c52130c278867892df205c081896e8ac7290c52b45439026158c2a182428213207c12284c5045e0ba4084850a921f013c487814c803b0084011801d08ea1faa53dc11f0481281e50385ec94f3206432c8640900710b44014a77952a2aaa0f7c81d16a61bec0f74925904a0af4492490d8572243231aca7503a2184a079c0f3029d0886325822088db28ec40b8815144e11b2297c6350a5d29ce042884694ab0ae416582cf0f72207a087c10f119121d625184990ec921ce07b815310910836106885c80db040c027887310ea01b452a41bb820621d40dd84a30e7114be322852e93ab207411989d49127205c216814481fb03f4449478589da1ad2193cbbb064e2ef2142c81d094e10b41428938850f129c11682868d6b1ad440d45e9809210bc2f481448f071e0c0e8878480df205c424806f108d14ce299881284630854118407580ea2092236c8f908d908ae1b2822a8e8327e43a040bd902a105c05e8814930f207c2628986817b02f442c84c5006e1de2268c74b09a114be29781e694df205c0ab8779005a160a536c475098122b638188ac94d71dd419484eb115929a624584750b39281640b81571409175610d85d4840f08441034a65903e0ae434149fb93f615f440d49b99036205432384f30b261d2c26985ca92a713b44dc46638206198a12ac5db102e09542e8881481cb03944a9458f93522684220858e91ab176412148118ba220621f7c8110afd09de29d827716d502be1f780ae83cb205c0818425073202140f288d48b77083c2dd4a5f8942254245ec8170246010445e437b90261d7c1bd44c1892a1302265c7bf102e08d42654a5b870e22e41d548418582210226ec0ff09b923fe47f881a8a83150440b4849902e0534424814e80d701ac0dec097037901d63b4807494b308bc18582fe94ab27e407c824490c308641eb8860937f13ac4c04575904a1bf42ba407d902602244df40758fc61672038c07500fa01c2529c5c70d59293e40e8373046e275246dc81d0dc6236a463c5df085e231c4424911870a244249cc93904891b9e53581ba84ef14ec13b86e716d129364d085731789029604280a48deb1fe4526469f8d3e1bd2526c6f70ed2294a3f5c3870d5b091430286ac8edb1d2c3f587b30c961db2303c1750c0d291e2ff8645110128fe3b981910651285e2508a0c870722841c149ed904a0e5c25d82fc92d710242e3436789720d9a49bc52903cd24ae40b8425126d1ae640d86b90d790d1605a8559142e0d1248bc58103ce00e601c881a86cf0d9c1ee4915922e0902484c825128626b2482c11b122910de209892a8453121c1144293852610dc40a486991e221ec075479390420b343c944fb88ee13ec412438187022934102895d144e28944348a4e86ff206c01c837e863f191418f407f802a01fa42ec2cd10b912760ba890886370e5c18d423b893a08ea457c645115d22a624e88a8900b0be440c40b181622072334c805103110e61008438837319a4410409b8372026a0c8c19105f123764f6881e917b22f440b4885920a205a0b3c17b02cd21c644288168ea725ac40a41298c8e04a2179c75305e51aee35d881a86f70dec40943f5873e21c212ac25507e90c8619088248b37166c4104427884e207a425c5db1031058e0b188248fa70e7c0be89528b3b20943b288dd0b390e463e98824818307ec06040dd87220372055c0ab10250aa6154882485ab0e7416a47c58df2212a1d6c6f9147d092640d835104910b4e1d682d28c07207c10a830b0f8904de09b80648afb15f40f68602891330542444a45811e2542265c42f0942132a520c81303e6018a511c4a10b6d2436262830285030eac486812e80a30a2c028828080c7204c04689be80bf017c03181a08b0b03b42c249eb8ed2288a2c2c4170b09049e093881489df13bc40d491d923a2092144c22d051111fe23f881c93a71f6c4f5447f88fe08dc145492b9256274a4bec52b12f90a7e14f882493f3053402789f8851320741448849051528be40f821b0b7128b624382110b75286661d8c73143128ae381870105f2206204dc3e11029000e371800281270d4c1a689a680d3024c03481bc80df026c03781bc8d5f0d4c1a688b88d5b08641d1423d8d5e130c356823c8ef7072c0a9877a9387072c08a419d81da121c4e1819c833707340cd43af870a09143028219075d0c6e4e58497063528a608d8814863f) (q (ReplayFast.packedGroup 6 0x2d447a412d904207ec024881b025a063432c8a5510260da439f833f015228dc40a8223104a1254428832a831b07ec1b988bb0b12183440d88150a6a191420b80ed122e049c0c6818514410dce0fd84f71025080e1018372844719643f785e703f6012437a876912ee277c08e82130bc2160c48488510a1105be0ca8a20825b206c41085e703f61914024810d0efe105c1f3865910260da42af80310e7e22843c985e501c6160c2b388470106030c068812d0406088c0b7850f06fa20441bf43e78efe23e402485e7103624e4410810d147607ec5448103094226644c2881d0856107c0798595117616242c8850313662a3c5218a570d0628dc22e88f913662a3c5218a57144e19f45338a9100160e042bd8b3f0f9a24f4250899916a6311c5e888210aae1f9c19489a30e9e292c11d83e70f822d1c30b85dd08c20b2c13e446198e6141c2ce87070e0a2e9c5c88bbd0f311176412846105960e1c0bf865508ca11742f2846f0b060554310479992661222079c4a102060434409836900621cfc18c824111421794035802f01e6288c122477f946e20522afc0b50abe15743cc877f0a0d24e641082590836183440a4933920e2942485cab314ed0c764b6831c81e7054c079451d90420ae428e489391e616da1c1c81d0706224a1b9c22306e512460a98157092226aa1b1c8130106033c1b180c280d312640344379903e086c23a82e886e70de41bf4283903a08dc1b982828caf195c0608041102d1bae1b488208d271a4c48545c99366268c3b38933127a23e42aa8a670de61bac51385c914751d9e49c8766947315dc3ea47679472205c4d989a3127a1bac3b34933934624f41fe413d9512074409e47b18b5224cc3d84a7f952229de0e889fc94df29d44f54579805213ba1acc2e905c601ec1ac86450af108fe11f881e94db131415c8306946b205c08184a1070a07943734a07870e16da49bc645126d0c864128a710641278e3b8841a913f022434543ef919a30b41f743cb878e227c1e54979884a278a485c673106d071651a81c48f0f1d2c3c3488d902a10244a54767902626cc3b38a06881b205408d840d10fd10162068404809b2e9c02647f1892a25e20aec82509d623ba092c15d024a206c14b881c855b242c156888c8c872094380893e8bbb215c50e87f08ba7174c40b85c90bba205219cc5590c860ce22f5c4130bd6289a255c4ab104127fe11b84a106e627fa505c1cb141527660e689d8927328e449c4a518b521ec450eca1d16b9015602a802d028d0a3e40f86ff0be109e640d828f042e09e2519c819094226642ed8816940f299c49486f293ab10bc3df881703e6040c4dec03d130921b640e8017002a237c4ea46cb839a181450346c98c8e205420481288d7b1b2c36486bc80a7211c1228053025513de04686ed10da24ea01cc4f7007121ae08184a113791e964c288148827104c52b87a510d619e22e1c5c3014126164c2881693ef205420b812a93d7173c0e889fc92d3204c4d9893d0dd5155652b88bf064912ae1b282530955118e53188bf0f010c6640981f312d10c4e42384630547211c1898319134d0a6641284950aa907860f082a30bd9078614c81e08d071ea43d04149902e05340a480f9007a131218ec81f05720c743418091048921ee1d5887b074d1f4e54481d115220bc2070c0e10fa50c961928a570f4a21ac33e4939951e290c3d285eb144e19f23dbc7b713ed0ff654783fc8f632de43d847c396f21f0a3f8cb790fe11f3e5bb87c28f831f043e749078f822d8a328c6510f9d0f9e55483e690cb2aa4528438187022a0a005c381001508161028a808f530814541470d840a002a149c2930e191e0614987808de70a4c53f441388261bca3c1c4130f510c9619286f28e871d643a1420d802a0832036c06d102d08ee11d878283cb022c0f246f9927220721c1c865103a0dc407f88de86ef29bc40a401380260e0a03fc01900fd07e61bb81f88b5716ac40946bb946620922bac6bb10351346268881a81cb05c4072449d857a29b20dbc1b70ae909f61c3849c816302c413e46e993d62092249c117092514f637c853c810f029c043460d8ba220621adc6ff0c19006e00d88168357004437440fd82e203f20c8c1a70321026e0d5809a815f28ec1c0835d120e2acc1ad8113152602bc53b45f78e0617da4fbc57b13ee0d6a549ca830f412a3e19287a894ef2a0c53f870a94532a240e88a769333040c4de490780162a0c2bd48c589d624fa426c909103d1cee40c87138cb21cea340c5d1145119ae08f8a5e8133204c0418099018515de37f86fd05f22062291c681108d124e07f866a87bb148c1ee416982d2206a244cc150ffa1cbc4628488810f0b0c04341678026059a1f8c2230aed0f7642683f083f307e424984b707b911f64cd83c10e2616ca176cc151832241c35382ed08fa0fe2324c9990c9203223ccc79910412a3640f82b90c05275e2f188188f57275c3d54867902e10b40818a8d03e6011c43348d9902e07cc46c4391904a1bdc3fc83908ed72e9c4804639892a18e2014c76b005214ea052c1cd061e029253dc39914f51d0e16687428f13204c041809901910c064128477070e05d4180454f8a76153c50e8788951b205c023842d12dd2a2e2168370846708cc4e84a87904a1c0c47749478ba22062421c82508ee) (ReplayFast.packedGroup 6 0x174432c881503f6012408e85e1042612dc25982cb005e03842c1881d0122024c40f835110b20de2049c1570932024c1518847045e0c1434f87d081270084303409182aa040c24c84b709660cdc1af8335134e244c048808503b224ea048c847045e0dbc285844d095e2142002c049005e001403a86e9104a1da43f187650bce2084409836903f60b3c25180990ba22054048881f1242211c08e858281231bf437f82f8800b024440f85d1102a047431f8069104212dc25d82cb009207ec40983690e7e00bc2f38645029e160c42c82770cb6024c3d38695000a14a417c83bd000219cc36385e90d7203fc44e4005809212cc25b8159103e21644098369059609dc0a9815702aa125439f814f097619140f3822501a2211c002822f08f6030c24a82cb01520ccc42881088187032c06d85af01b20dbc12382ef0a1610e41d087ed0f4616d2049c81502a6055c40f82cb009207ec40983690bce206c1018351012601ec13a898706c6279a049c0490b02034430188468123084c0348821096e12cc02481fb005e179c2e88815023a0b2c40983690e7e053c24a8583012602444bb8312812713dc40940918bc21f142568142805f2f442f38a3b182a00bc0488595127a19644d98a89151e290c2aa868301862e4c0498c730ba22acc0578815144e044c47c811d0cfa299c548890b0f82154c2f38a3b0b2a26cc47c881f172607ec0248c2501e60f6c267881d16a6311c37d86170b5220045cd853b16ba2d244d185c48127030c04886590bce20840fd80490ba2205408e8092818702442c4802f11761d2c3a74091904201240fd881306d200bc03485e70186179c410881306d200bc0fd80490306174440a80fd103e0ae431f82130bc204742c1885904ee207c15c881306d207ec04882948187209425984b7092a0e1c2db80c3070e12542db881306d207ec3a5863f0ba2205408e8583108e03443a740c3903e11d42e88815023a160c0ac8155108e21641b180830c4e22e4061809709b103f62e888151042204c1b4802f0bce07ec32280490a6a1f9c31f82130bc204744a1858309fa23cc2db8223108d00be017881d01e712844cc402f904203f401785030bce1644034804901e503f641282cb060103ce32c881b03f6183440a841701e6040c40a84a10aae0ca42f0811d1212160c2298a070a4503ce40f821b13dd0306409860501aa0312017c8211036179c02485d1102a047440981fb06d223d4054808d06321cfc0798103005e204440a88a101fa1ddc1668a5f000208d44c889c3098a207c3e282f880d32084060881f057201a429040e1820610b44c2406980d2038426b85e703f6012408e8103099e0402034c5e700d2207402481fb0ba2205408e862880d3030440f892501822e4c096859513662a3c32c85e71476290c2aa86831566044c02481fb103e038445d85d1015e2a24513867d102a23e45338a9112161f042a9811d0e9a178428186fb0d2a208415c857317a2040c3148583099e05142f48b5310b2311c21586170b5201a46398489174e121c23c84eb138228fc17c852d0cda1e7c358835881271d340818583028a10ac034c157103e216408182b9003a091404280691276146c0ec8092831b266c156412d809204b4410882503f6204c1b4873f11ea02a40c6412d9042060c09680e10bce012434a876909ae1e9c0fd843102062612096c0c1103e04b44924183809207ec2f381830ba22052096c215023a01240fd85e71042204c1b482150182207c09682b90b06216431f82130bc209dc14ac61d011a1c442fb84eb0652247213bc813011a0c6408184a1132201ac44342158ba22052096c049025a07ec10a42078726081a10ac82110260da439f814e8307204c1b4873f070621b42f2414f86562072096c5d1102a2084060804903f603842f38091903e11d424a801d012204742c1409190260da440f82b9108e21640ab8153010625dc0688965018629b405a8091047224dc17188050e021a5a080ca3708e61e92070c0c1103e2f442f3804910362cfc465881d16a604042ca812d0c1a060c40f88210572148440a881b0cb2208440f8351057207ec08189850856107c08e874d0b0605540a7847108d6111c310829501c225020c1cc7300ea2e9c32c8a89102a23e44d98a3b151e290c2aa8a270cfa299c548800b070215ec34187cd103e15cc5c981fb020626142128c471566242c08987c1168e154c4998b5d0ff62ecc5e4858f0ed6292c13b414f82ae207c42c82e9130e08540348846825b030440d860d102a105c40f821b13dd0406060881f103620842f381fb0092204c1b4851d0e7e095c12d894103f6204c1b4873f103e0d4415c8183020204b427b860306420bd451b8977102a211c08e814e85eb1f8c2fb86ef0e022012096c21b114228dc40a811d0fbe261407189f1107a160c17a842b090227a41b189a6818304b43a580c1117616243a7432b949e200c46f418d90a20bf2060c821065601240fd85e7104204b40c68815067e204c1b4873f0e961f9c3a780d1018212545038847023a160a060c0c1015219fc450811d0bc2160c4a18893108d030640983690182186433f83290bc22422195c825059612541c3832a81a3204c04180d101850cfe410881306d207ec05a88f48447020c06180d103cd0636410881306d204b40fd80490c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4022885e8013196c00441839036205420b82790305099e2ae82668463206c1a88230849f10b408e8884847b01140704219903a234c36c82390f55074e4cd83c10fd506f643082448307284c122415f83ea0d9a0a6c385094208bc1eb897882732cf440d881d16a61bec2df4109968e07ba011c0490a0a133a002c14d0272156408485ff0c8a008c3b18a35000905363898138828b07cc27b4139946e04244108815000a046c1c2881306d210942ff8645120605140028425070a205448181091042046c40983690bb604e42ae8955029a00141c689ad0dfa22aa0a6c81f05720d141a9834d0922040c4ba41458942040c0118525028a02d452081bd1221051625087630f3625c42f185e105d2213209cc1091042176c002840902360e141b484250bfe1914320879b0bc617840fd8691027200141c688208273242440f82b905d2280c2518688821320844f6800481df15640fb810881d32e9c41a80d31765038e5d387ff0ff62ecc2b98b91005d034e3e78a1d0f85033640d874b03060332057c2cb10410286409808d06d20ec2002c00505522082035c0a7113d00ee23b82ef0141005600a8320804f2d4c40e8617047d008e0f989cd148d001600280f2803f0b2c167883a8017144c1bb40058ba2009c0a288210572156452384a1020600140058019003e021418782e90e220dd403580a48017040c2508815028a191408e8559148e176c0a6842f000a002c40d881d0d2a20840138023074228fc51189370b4a00ec40a85ff028a191408e8559148e176c00280270016207440d86951042008c1d08a3f126e040c250814d083e10ac2178377015e057c06981e91029034e069823908d21902069c8e305a500ee3028245065a0f22011c81b0206128440a814d08e610bc40e869511621e7c057860501a6008c117830b043200ec12740d3885e2054250881d108e09142c1826f01d2171c11e81fd07120e2c1df86d5004a0dd450640af902a055c3a98582807724343728a0080171744005402d914223a2005c02710420ae40a284a1020600142ff86450ab222040058019003e021418782e90e220dd403580a48017034c2ff81450ab219144408815023a176c41080270942040c10d8417072a018400583a10ed2288c2e38847048a160c41e803b01c62172005c0270ae62e9c5a98145072a176c51d8a27102a208407789b30cfa0d7447c8ab30016268c49e8a890b8a2d245ae85c912ba1ea43d087d30c2e00a43e18bb3179202bc3e085dd0ff6178c2f084a1005a211c503890912020c12016c8150bb604742ff81450ab219144408821004e160c01681d281a717fc0a285590c8a2204013882105721284081800501a6006400f8085061e0ba4388837500d60292069c5ff028a15643228881102a04742ed8821004e1284081814d0272160c0e9802d8572205401680350c0a0a54069822f13860912069c4a105fe022c0694295902a270c26241d3902a04744fb4139857212844238139144629641c5808b09062282035c5ad116a01aa0a6c295136105162e88027102a208440980ef857202341b4871110b212844e781f30206176c08e8583029a00f4215841f077e0ee417480e9022a074c0828481082a259c1d5821b08e6206a013c5d101de176c40f8145102a19142ff811d0ab222040428027011e155c37e82f8804f207c40a80ed0942040c27e8a23121e211c0138583043e109c40d84170e6e26320a2c5ff0ab2191444084a102060e5437340ef902607cc41084f70c8a204c1b4808d03e6205440f87e7094217fc18c8a3905ea1874077843b1386018c0a2433387161372195c8df12290c6640989550ee61dd440a881f10421bac3f385ff0cd2201412586190dfe023c30d88f311ce05e44a880a90cad0c166238c7317a2163a17ac2cb059e1682014cb4916ba00a209fc13f12060912177c47711e1040641c8958800b17fc08080050c8a156432042e985720da44d54295845e0f5c1e342778712132a13ac10d1139080640a841710f620f430241678112059a080c813009217fc002864510420da421d810083ff008c01082ac824b07fc1008124847f16a441c802e844b1dbc1c84075904a17fc03a4223967a13bc36e87c2809b01344d04215903e2e4c2b98934842707ec2c142038002286a0ebc425072e075a0f3c6cd0da21e7a07ec0fd152107661c3884083af046c20241838aea19c44ab416f806212fa0a9c4bf04f9053e545881c828b1e2412241438fce1bdc38b412d8b9e29da084c1ff0a5d040640981f311e9002e544800a81fb1bcc45f8a6681b705dc32040d194ce1f4a065c63d0009005600b8015128212a2061c21f04361ae204cc81f0dee08fa049c403099d024619488c480d3185c3d8402f968e24ca005ca6714fd001626b811d0016001432c802f1042179c0fd8049020618a426781450bd22074239885b104a0e84162817502dd002e3068815023a07ec0178005117619642c880690122207c2b98b93104a1da43f1887500ea2e9c63985e71476002c2ca89b3151e290c2aa83810af61a0c59f87cd15122f4402481030c52160c267881d16a6311c2e88501102a289c47c874d02ae19f40eb8a6715220bc432885530ff6242c5a3893316ba2ecc5e4858f0ed614ec15680850dcd024641286e90c321bf417c40699036179c4108069000a) (q (ReplayFast.packedGroup 6 0x208426784c111f22cf44d1878314ea1474102845315660d142e8851514760d74513867914fa0fac24289eb0ca22d1c0178553028e0d3c5cd8b93103e311c1ed8c150ae6011c1db8169184a12ba0b3cc2515660d142e8851514760d745138a7d07d619e408989eb0ca22d1c0178553082a14b45cd4147890e133c47c89b5102629d44d183dd1386074a023c81306d200740bc8387090e03b4023842d040e1d643248147023a059c19544d1863a206440d84d1184a2e4c40f84cf098223e4623881307b62cf460a89a30f0629d428e82050ae61744513841314fa0fac3e68ab3068a044c51d86510cf2154c4f58b47005e148c296c86703dd134640f88210911130626b8818863b204c2678821063a1304267831d1026208405480a714f5130608180e5094207cc050808d029a0e64520862f11490b9e26788f9136a29d44d183dd1336039417343f5870a11dc1fa89cb0981132e0bb84cb0d220712260c2cb098205ec19b431d9032174440a430f90261d64173c4a10c5e134202bc3d3103e121c2c586af020a137c18e830f00ae0b9a280c419081226e2001c5a70a02000a294c5590c8e25f44ee452397262e6c5e8840e89a3204c0f9808d01420aac39043b9894222420fbc5d1103104961ce83b881cb045c07240b194ea268c2098a7d15222cf440d881d016214ec3c0812503ed0f662f2832a850f2074143824486e3133c079881c84cb2074216804504ca0dc20a3c6ad108e03e40f9814683d70e1c21686d7046e12541ec409f83d6060443e809e8993230441f811d0d310fce4d1878308260c941f98a26852729d4512829309910c7e40c85590b7a20fc08e8995063d13260e889fc861f207c15c848711ba299412241ff8ab2178c17c850d0991058653a853b0af207fc0b0813c85c7206c34d84d081632d5443288fd016101e640f848700f20c3c15c82e287630ec43328b910ae60e72290c41701da047441e44dd80ee1792242ca750b9e13721c7c81f04360d442c28485071d1476102837881d7121c11480eb129909ee3a585310b4a15f2097c1ed0c8e04ba0c6c34f0a76063413d82ae81d7121c07582df1415063659e8b4716ba063228dc3510909144610f807b0e120b8a287c36d0eb20d0a0c6c18d09dd11c64168833072211c20c6c53b031a0f7213dc26f024a16ca0fbc1f704f5142e39182b68a130db411b896083ef07dc2d94437934610da1ffc9a3102626cc1ff4505934625a21f7c9ff10250c8e19183ee89fb121c43b44f790ae177414b8930886f204c4d9893d086d13760e882f0844b1f8411242d1834e0b4226cc10d13ea1b22163c729134a2792067c38501da23ac163892f03d2033a267c8190bb6205a265c60f0c220eec46a40cf83d6033c45c44c98a5622b2262c82d093d12be4d48829067912a64148383135212bc39487fd134a12a2257cba701c6209c39782b3077330641dc44a98e5e2792114c1cd0451127e60d83668933206c33d87b511fd00564108825002a166a238cc3f08e112461c98c25044d0ffe49e83fe86cf30944078c2918820d9c1fc85b106c50d062ac865d05a219042a288ad0ade154216cc11f0577128441082b906d20234264834306821d6411a887905b20aea1dcc39107270e4c1dc412d94ee04b4494829282032d4c40e810107fd1226160827c890b207c16185b88907203c2bf440b8ae6102a240c825057a0c0223ac7830bd50e0641287f908e908c61c087a081bf037c118402d805a090223ac6f70b3d11c61c68a18880b2e9c2b9840485d320743af82e888df185c22e43c996a62cf45088109168e038c07483c8880b1fec20243e7967a2e9c40e8109168e0a942ee80e906fe0f9a1ecc0f907b20f42234cbaf08d111ae1db8469887a0cf650a8c3f0d4e1ff44d2872f18320e4c614833c864b0c942094465988e1a9a230c42f0f7e03d202cc103092e1bc41e68058854b1f3c15280d288bb215c2ee82a58df60a92202c72f080910ee20b85c288730b044104435885a2462213c3a1070e24fa14ec7fd17361cbc1db8829101626a414e44158ae6103e3fe83b707cf10741f343b986e60ee2205c7fd076e0f22192c8bf0ac50c8619288bf0641101646783e688072d4c40e87e5107219421fec37f175e1cbc1be83e7901626a41b98a1507730fe461f83b887931cbc4d4880b142a0dcc61f840f07731a9c1b143b18d1e2f1c21a439d978a1a921c9c8cd10190e464668c2e871b26244064383976a2f2a1bfcbb30ffd0df65d98bca86f31c342bd437398e6208a1b3cc730f390d8e63986a286b301ec2cc4279885a09e2127c24f102d014e029881485a3175c40c400d801a0b42106c8c51049005e00b820c83cb214c0f242678bfa099a0afc49f02bd0b4e169881885eb0bd440b40a18022028214dc5d5103d0386070881683c31e1c40f401385360782007c00f002501fe006807e86a70cfc288434d8ece204a19cc33910310d162ed881885270cfc14941b788161212072c38b01c9069e0d381b680d301a4013433f88261bca00ac25b00290cde204877112090cd6409836901910cb660c8c3f116e156a190c3fd14ad0106496804110a108ce1ce8232863310bc49643058dde178417fc5e309d50bd608b80ff12e9042640d8b3d02110ba646d868485a7198432042cf8d1e15cc416429590a208cc12042798c52) (ReplayFast.packedGroup 6 0x46c0818763110224ac53986e682b70e1407289cb04fa0b5c19b40039032133c40d8371008e04942f188f901da015c5e8855907b62cf460a89a30f0629d428e820506b6174441f811d147e289c2098a7d07d61f340018559107e17441ad80ed10361d2c280812700721e5426982f88007311c2ed80c51476309420c898b0cf2252c093815b090a173c01c80030ca2057c5c8855302ce0eec0ff4167974e03cc5308139119e26a419e8baf1736242c084415f93de0b7c0ce412590360dc440c8057102a1eb44dc40c590361a542f0879f040e090c15a86710d821ae202bc8191036011c49e83db167a133c60a89a30f0629d428e8205103e2e4c06288f900ae311c2e88a27082629f41f587cd03a2059c5d3857303362a243e98145152219444d985530f021fec31b8b47005e233c20e815f070e176c51d8613069e2acc5cd84b1175e209c30f812482bf305440f816717262cf44d1878314ea147410284cf008e206406280570ba2289c20983eb0f9a29f40cd87d30ca2154c5448a9103a224f40a289b30f0218dc0178b47131e2e9c623881b104223e459e815f17a207aa0cdc1670942133c06289c3167a268c3c18a750a3a08140238819103e015c2e88a2708260fac3e68a7d104223e40768b930ab2305441f811d034a066c1c385db14760ddc33c822b090a173c318855302bd066e07684870336270c2ed83770d5906960d681b10349059e40d84cf06e2011c062881f1032015c0b38bd10ba2289c62388f9172624f460a89a3138a28ec0e941eb984a040c1ed8a75091211245048ab30b2e04f41a78b9b175e0e0c4d4833d17762ef4193832f0c4d074e53a841314fa1e0c10283eb0fa62cf45448a9103a219e45318637005e309428e87cd0ca2154c1ed8573028a03cc4d981090c262e6c0b4882908d5059e4e181030ba2178c34a80ed090e1564304883f023a066c0ce807b14d6176c0e9841902ce262a0e9c5e10862083400e87eb108e25cc3bc4167900e27ba0afcc4711f20f6c59e8a75184a2f442028ab313d600ba02bc819099e208406280ed103e121c1c28425023610240db88eb12d617442c5815f09be0d7c02b40c59032174440a4047808e20944378300808f0c74623881910260f6c2678c15098223e40b385d1144e011c6128ab3068a2f44062417b9026020c4c980c881af03b41d583d711e2204c0a28609023a05ea062c9a3147619e453a841314fa27ac3c1820507d6121459e8b47120e14743e6865110ce0f9a023c1f9008e2e4459e89a30f0629d428e820510320c742e88a2708260fac3e68a7d1026059c41083691036133c5d384c111f203b462389b507b6305423b838702f212544378147096607ac5598345022628ec3288679184a16dc2a989eb168e00bc48380c5099e130408e84cf06e2206418e84c102ce074c2e8804717a2104420c881310422acc47c8a751346289c2098a7d068a28ec33c89eb0f0608141f58113167a2d1c4838b91005e14743e686510aa60e1c24a881b08ee051c437817903d607e425983130b6e30943a58ba70d2a311c4da83db182a035c1e0803d055e160c1a781f101d22e6c18a846881af0e1c30289b7074610c410f87c7051e18ca062c2ef07560f4c06b8bd1055e0d3c0748b9b13522ebc19e88e5018a02d40a283450c1204740bd4213948a18620fcc4cf1026059c40c831d03f230940238b91167a268c3c18a750a3a08142e88a2708260fac3e68a7d098223e462383db182a2acc1a281131476194433c855313d62f4443383c8825f122c30480ed10aa23cc3b985b7108e04ac09780390b822012103c6ff0dfa0be20fcc477070e21bc28c41eb90260da43c489e1046a1d620bdc0ed108e0914140803d042618b20a3c42b03f1011e59e89a30f0629d428e820510320c742e88a2708260fac3e68a7d099e130447c85db147619e4242865102ce011c6128c4707b6305455989eb168e241c5e883ef07cd011e0b38371103220842b98b3d13461e0c53a851d040a0c742e88a2708260fac3e68a7d099e2e9c26088f9188e0f6c40d8c1515660d140898a3b0ca219e40a389eb16920d3c48385dd054a03a4612817b08a6011c0b48b9d0c3e2ebc5e8833c82f7133c1b8881b10260c7440c84c102ce20841a28c25156623e453a89a30ba2289c2098a7d147619e44f5814716921e0c10283eb0226241c59e834f01d20a9428e87cd0ca217740bc8573174e311c1ed8c15093a05ec0f58169173a187c5d78bd1067907ae1b481eb040e1d641ec41d3899e059c5d384c111f2206c18e881907b62cf44d1878314ea1474102881f172615cc0e985d1144e104c53e83eb0f9a2acc1a281131476194433c855313d62d1c1958c150ff600bc467841d188e2e6c5d7843d071a0dcc1fc83630d4e30fc6128a1486570fbc0f741d382ce207c2b98b931032133c5d384c111f20c7462383db06e2206c37d8b3d182a268c3c18a750a3a08140e9845310422acc1a285d10a2a28ec1ae8047144e309433c814714fa0fac5a9848513d62d241a781690fca04e450885dd01d22e6c41488270c3e1ff420e839d071a285419641d390de09f20b3c4cf1026051440d837102ce0eec40c87c505f1059e5c9881f1032206c5e884cf098223e418e8c4710260f6c59e8c1513461e0c53a851d040a059c40c84d1103e2e4c40d8bd1063a))) (q (ReplayFast.packedGroup 6 0x2a444c789fd027a020c0bb862f02e6046401a807d0252021444086e68107205427e8b91167e2d1c36e8579173605144d98a890942040c3c18a750a3a2acc28a86510aa630541dc813500fa022c2a581bf03ea020c623881509fa2e4459f802f03a21e0c53a851d156614543288553082e03b4513881907b630542ed84b1105212a41c1847706aa26a452d88e5184a0cf2041c815082e0e1420686ca80fb20544e182ad167e2d1c36e8579173600bc072810d082e0f6c2f28241128221fc01a82450306085c0a68b53091e311c51e84a880a7268c4d9850508c500ee0e88a8914ea10cc3c0831702c100e640f800309fa20542e888188037133c40981450036133c01c80031026206427e881f104200c41c4838b0eb20e1c1d086090c9e1fe41b482cd02f60c3a00dc0030072105c26788f901da204c0138b3f182a268c3c18a750a3a08142c28b91104200c401d8ba706d20f6c2b3810d00fa289c2098a7d07d61f345598345022628ec32886790aa627ac5a3802f0106309400d8039099e045c3c5401b859a09d43ac808905ce05ec06486dd0af22e6c05e811b0036014a05ecc4717a20ff2041c10d10260da401880ed08ee0d540bc8a71028e21ec13a87590e86022406080c880fb174440c403b899e204c0a28039000616145c889a30f0629d428e8027167e133c40c8371103e208437b8ab30a2a081401d8a2708260fac08986510aa629f45e8841701da159c1ed872911f226d460a86090ff20d1400484fb147621a433c89eb168e00bc0418c47017a133c00188190072208440980ed0c121fe427d8417074a083c018817914e212fc120875900e610ec0f9807c817b0e0449f86bb184a1f744aa840f0a42194c5cd82451462266c29d83dd0db9020e3fc86090dee075c3aa403b8ba2206201cc8190ba22052013c4cf0106047401d83711032133c001808301ae02f401c89c514762acc5138c4709fa2e442ac8bd1082e03b449e8c15134620f401386090b7a033c3b981290dfa09c442a889a804f1e0c53a820508260fac08987b711f229f433c8a6f0f82154c1ed8c251512051409e81d1138603cc4d98b49138e009c08081ef053900e627986470b2600e206bc5e3017a105c0768821023610941c289030ace035c41e82450336046c2ac850d019e059c07284a100fe136206bc19b0a51033e1ad82f8817b13f440f409f882e03b441e881f0436121c14d89490cbe2164184830d017a0fb4264809e8107135c40c4057903e086c28d40398e9613cc2d180388077000c26788131042015c01880d906d2043401d838b059a1d640bd830e8077133c02b811d13461e0c53a82051032020c06785d10bb60d741f5851d14fa133c02b88f9144e28ec33c848508422f4405a80031042204c06c810d06d22e9c27e8b9107b630946238031082e03b460a883d15660b9c53787c11692154c499803b07fa2e6c0f7886a8077105c0768477108a192401d40cf80ae03b426780031042105c2b380d9021a204c1b480311022148406781170bca0b343ac81f30e7e05ec09f40cf9032015c00180cf025e035c37e82f881af015c00184cf1032208404184fd1722268c3c18a75040a204c06780d9028a2044513841307d61d2c55981130f6e23e453e8345147619e453787c10aa61484092810d102600c420b8477108a05e43a185d1068a035a092cba707b6309462389b5182a049447b899b0ff60f745a48933119e1074405837307f20d8c3538c3f142a2f444d4412f80ae133c001882110260434018824b048217943c54125882e04bc21d40d9899e0dc400188131032015c067814507761f1417c40cf89fa207a041c4cf1042000c4098057006203b440c837104b2046c1c7874b09fa0e14212841b03ae12e425a808301da0e1420b8567084a13f43a5811b0776033c30487f90f36193a067c10303e6270c26582f90dee105c2ae852b0c32142c0924083828a18241a280831206204c1b484170496157429586ff0c3209d415b89fb011e0ccc17a816b07a60f5438880d902bd020e1c28425102600c41c781d704b20514481860906d2106c25c80ed082e159c08d8811107a091404182f90ee61bf4346864f10aa228c067815f86760322092c0ed0496184427d85bb1105015e40c85d11029011e30887030e7100e63d6869511860f8434686710d7d000e00182a91041000e55983db06e2206c2678047024a206401c8c25182a015c5e88003151229d44d185d1144e104c53e8a9103a223e42ed8a3b0cf2298c31b8b3d0f0614741028a290f9a1f4c3288b47120e177407580e30e5e202c0798b53028a26cc5d38c47127a1bec09e834f01d226a41ff8a15009a1fa417640eb877607fa01cc795008e206c1b88819099e208409285e300ae0e140cd89c50a1a056c59e89a30f0629d428e8205000628a43e68ab3022619440e88a8907e629f454889fd168e241c2ee80ed0ab2046c280827b11f22f4449e83db182a17340ea819d1036046c1c288210bc61a54076874b0ab228b418d89ef02be174410f80c303da145c2f08039128607f40ab80eb02ee18bc19c82d311f609ac3ee87d902d906765c8819d10361d2c27984d30a510676513819d10360eec0ff419d974e038c0a681450e5e26cc4c7813d069e03a44d48167096207b40268827111a306453084708337126c34641678942) (q (ReplayFast.packedGroup 6 0x18c24b808d038e0b040ed8103085e09dc4ea802d00b21d6403840638192204c04680b512aa018c06388b1012e294a064c5e10bee190427582430652032c343866d0f3e1aa446940c1889e207434a80050bfe19141ca80ef049a047423082e8817b004c40c80050136008424b805103b1026600285ff0d261da405e85e30bc20be44ab84eb0ac2291c04781ba80a3207440d86950c8a207c04c85350e9619fc2bb87e70dc603341f8838704321dd402840bd8fc60c1205dc67f0f8a25fa05bc81d13462e6c5ce8b9302d2126427a8a270f01026640f874b0131026e410809b112e210a04dc86f092a116a010c013103600843a588190c8a19fc04d8819002602dc010881b01760e1c2ed881710ce274440982390d1a02ca04dc81509e6170404d40bb800a176c40b40b790420aa204dc81b102a13cc04d87ad05c6090a059c3ad05f101463ae86010e361f52020c6770285008640c8013008200842ed8816808300142ed88168043004c010881f0ba2176c40a804100a2219c40940518ba220542ef85db0ab211e452382f900021cec00e82788083174440a85df0bc6178427585db0ed21f8c4c0842d10ce204c2ac8a4701ea0e1a010c8210551001e0f48006802704a44d1878314ea1474102802100362cf440d8013103e2e443a58041103a2d4c26786fb0d2a126446886e111f2289c2098a7d07d61f343f285531042225c25d80b30026010440d881d103e006c3a588d10dc21b7c3d3867b0a2e04a444b881900a2045c42140b390322acc62385db15121f4c3b68a3b184a07440818a91027219e44fe813d021205a4059881910361e9c40f867b0f921a7c09282a881672e9c29280e3028a24f402889b30f5e03043de86c50d8e0f8c29340518ed2210a020c819104201042ed88168083006c40d87a70026207c33d874b025212ec0208897016600cc1b2802102f210b424a82370fe20994081873111be2144028860507a102ce1d0876080832064009882100360084020886701920aa2020c5db103100ce40d86bd10b5004e410801b0026010415e881b0252008425d88190066204c1b480b30066204c00982bd12c502ce40e85db10b610bc2ef84951242280c4ea89b68067206c094801b0026010425d88190bc6268c3c18a750a3a2cf45598515188e12cc25b82bd0ae62e9c1028021127a00cc40c80b70bb6205a019c81d16a6133c37d85db0ba2216c47c87e50bc228ec6128a2706ba10bc2ef867914fa0fac24289eb14222d1c084845d01d2038c083849502f20af449083691406211c4db803d0d2207c405980bb091a1c4405e894f02ca00cc09b812a820f26cc15781d102d22e7430f8baf0882041c40d8c250d2a1e9c32c8149104e2e4c33d86b90d8a1b0436385430d1a210a0a4cc47073a089c2418bd11059041e54487510762089c1fd848281b3206c54e8a9f0c4a13c43158748816f20642ed8013057a125448f830b06ca1fc409484b709660084151842d1032156425d801b0082206c05b80d90bbe07ec32c8a050ccd03661b28237111e023c48f87a710b6079c36785df099a0fa40a440b780260af424a891f046e10b4010817906ca11ec1328a1704be0b5402882dd016e0b6c08340b9885a040c31c404187421da414c4013904211ec40d801b0f4e008440c8013103a133c34a85db0082206c009881d02522064267801b0976176c0108695112e11ec3d385590bc602e41d08769058902e642d87a30bc210c43de85df092e040c4ec80b91032036424040b981721204227869305f224b42868545115a07ec2b588808083204c020801b07421da414c40418862177c24b810313b2021c0f9804112dd004e23d801b00260e843b4849508bd04fe4148a4c826b15cc1db401380260aa2097c5730ff904b6073877a8027206c09681291032006c010812f103212ec34d84b3096e225c23d81350ab227140ff869d0d361434239869504ba177c2f08797077a2214275854506b2068408380130bda0cc4144413590260d14433412f8bb6205a096c2a91036006c3d38129097618ec40b844f0ec1049640f874b0cf61f84092412990420b2c13e4125903e178417c84ad0be1032640f881b019214ac092869b05f104964098559103e15dc40d874b0cf61f842c380c90a561e9c35a84ed0ada0e1c2f085f504721c7c38c89d10a81041e0d082e5020e0b8208bc81f05e6032430487e10ad228e432984f881cb204c32c8559137e274c33740d98bc6182440d82f30ed21e9c34989bf09d6255c17c87d70ca6151c3a4834709d220c42cc82a70eae15b4288873504e5035e59e8b4716ba206c53a89a30319022e04588168193207c2bb81e081832e6c5d78383087a1104413839d064502f6053868a813b283c4a9408b82ae00fc0a54085902624f44d989a314fa0c841a64083944e0cfc53a812d08d9008640c85d11029006600c8020806b068402e81c08043008444888630139006e00d882502ea00d203ec55914f100e60188844806b006c4128477070e125422f8820804f05e40b7401b803600e426780031042204440a8bd113461e0c53a851d004e2cfc5598515040a0fcc1f581130ca213f45c88553082e23e45138a7d1032156449e8c15021a074408184a100fa205420b80ed10321564304883f0bc617844278943054200d442a862f12be0c7a03eca89028a) (ReplayFast.packedGroup 6 0x14440e86fb16a62cf44d1878314ea1474102881714760c941f587cd0fca29f440c85d1102a23e45138679090a284442b85cf17a22a240e88a630c6e1bb40848b3d168e2d4c50880030016006c40c85d1144e309453a8c471346204c4d9893d0c2605a405080e301d20134031c06307b502860848b9d103a0a9440d8c25104a311c03680eb1726016204ec811102901c662383db0921014640b80f2805b205c0f984a11391000e4e28817103201c4005802d0006001402888250aba255432182f880a30144376881680e3205c050811b005a000c40c800500a2002c41285ff0c8a0e1421280710c82178c3cd85e1016a07ec275869110e6198a038c00b103202844108817005a124c1c2805100060cdc053824b104a205c21283850236102400285ff03e6040c34882c90176064440f8329058629a40388a5280a3002c40c802d0006014404e85db102d02764098825000a11e43cd809c80a320642ed8813005a000c40c800b104a17fc32285591102174c40b842500a102d641287f90f3602d2050c1f71029027632182f8805b2064005882510360274016881f0e961f8433d828f0133209430481a705f1007640988250fc21da42f0801c805b2714050802d102a208415c80c7013100b60168819017a00142ed8816817b271405e40ef904a1f843b485e1003903263ed87b3044102f640980a11032027440a8817084a046c32c855900162094304862d070a10240768487120626544a583ae813b00b440c809d000a176c40b409d813a1bb4267409d9032176c0508815167a074454489a3144e104c53a8a7d152226cc409893d0f0218dc5a3802d0f061a0c3e989071036205c47c8a3b0c260d3c07487a906f21f3432885dd01c62f444d48441174e002c519881d16a605a437d804d013902a607b812c813b23e40e88a7515122f44612822715661fa424f4081836e205c212811b0c160272016c00b103200b441288ef150e020204cc817084a046c081811f117a02340438971135e090410585ec81031c0417c402d805a1bb4267402d80162064016881310362094064881d146500b640c800b104a205c37688130ab200b42ff87e3148e16742a583a103c900b640d80a1005a206400580990102205a04cc81d00da209434988170942006437688130ab2040c2128815023610041fb85e3079a14340b38847090e07b42b886150ea62672040c4010ec100b61a2800b1032028440a802d0152020440e80bd103e0264016408d811a12840e340bd903619ec05e80ee81030d140368817010102a640c85db005a1bb440b4059827e0162016c8190bb62064016800b0152028440a8817103200b4005882104c6147c07a40a98152207207aca870c860be2016c02d0bb62062016c819001601d459e89b30142289c4d18813127a205440b88f9151228ec11d8b4708261e0c3d4833f0e16263c068890706f21f3432885dd17a2206c53a863503a213bc11180f5103a2d4c0b486fb173a2acc41583831352041c5e88b3d1366028451389a3102624f440a881711f22a2451d823b168e104c3c187a9067e1c2c4c780d1120e18d411184ef01ea05a45ce8a751036207437d8b5303a22acc415838313520de43e686510bba15cc09784410059041e40f87290ffa1104016c00b104a206c34986fb03a2028440a881711f228ec5448813127a26cc5138bd110322cf44d187690bc63094286859d15661f844158b93134a1a3c01640f58142205440b882104c6106a077c8250f8a0892063c11f010e1dc2036c81b104a207c3a586f700da19ec3f0828f018d03262ec86930a1a0d02063c7a71076235c307871d141e1e142fa40c181da270c11483ae817b1e9c3e440bb904a1bdc47340a9904a206c3498a8705f10206410826306da0d0c05480a7135e22642878081042102d6412891d0bc20bfa050c5d11031027615c8365102e08dc0818303121a20241ef812c813726a460d839108820d9a02dc365102e10a41318761073208dc08184a10736285c1e38123008a15c402d858c8133023440b81f310420da4212810309420aec0e382ab024207344b889f9045e29b202cc135025e26a4220805907b5025e470859e81030afc130406d903e1f8438a40639352110402cc2270725014640b84a10206053427387408027004c1234041902e10b402789f90c0a078a016c82d1836089c1b34021846e10b41e3401d90361d2c41285a106b602744a140138a6a12f4020400b9042206400585d11029002e40c85db102e056c40b80131032001404d881b0042207424b81030132076c016826f0016110c2288063003a014440981f300b2020427381c70176265c04b82110eb20cd2031c81b0026205c04d84430042207404c83870206001440f874b0aee17441dd80bb01da22cc05983a70222204c1eb81f3137a0712005c02d04de206c00980210136206440b881d01320e1c0ed8103092e0014420881f0e9615dc2e883bb017603b4459847702a60e9c059811907ae204c0f9800b0389016640b81f3003a1fac423803d023a160a028c817000a17fc322881d072a1564126811d08f21d7c320806d05f2032c21784e2805b008440d88170026026c40c80bd0182204c376881b0042205c009809b103202f406085e30886113c0028051102607cc40e809903b6125c34a80050bfe191404680a1038e)))) (q (q (ReplayFast.packedGroup 6 0x7641080510036000c016802f003e000c00e81751049007e40e8177003e258a00ecb3d005a2d5455989a30f0629d4102801b1032007401784d7010a1c2c0898a110a3a1454328800302ee204c2ac893d1366014440e823710420d945e887690fc2174400f89df144e25ec17d898f011e020c30c8b4709ee038c01980ef068a115c05c88168067311c5598a7502ee2a2401d817503a203a416884b1009a3094031402f805a207440f805113fe014440f8821057200b440e823706ca000c05b8051103e15cc5d38ab313461e0c53a82050006206400e80850e16044c59e8b93102617444d9893d144e263c041802f119e147428a8651005a2d545088b470bba0dfc5ae881d188e2f444108a8902ea1acc05889f3184a018a016c01b1032000c0168033099e05140ba80a68067000c02180030036206400e802d102600cc40d87a70cf61f2437d8177138a1da41038a3b018a1df405d404382ea2092019c81b0cf61d2c3d380330ed205d4412402d8006016c40d801b00a2206400e85db102e010c0a2802d17262acc4d1878314ea081451d832507d6044c09c86fb0a3a2cf428a8b530fca154c53e8c250d2a1e9c62380030ed2174450f806d114e289c3de88f901b219e42e781750169016e0ba88248087014440f8573174e206c40c801d0bb600b45c98ab313461e0c53a8205102e28ec19283eb022604e446786fb0a3a2cf428a8b530fca154c3fd8bd1135211046128c47000605dc40989b3127a15640218a790c8e2054513846d11f2035c1ee89f302d2089c03884828087206c40c85db005a28ec37d80ba805b207c40d8819003a014411b882106ca0ae434a801b000605d425086b3104a027444789c508e6287c0d785df118e21c44dd401d90420144001801d103a08dc2118263005a010c0b88508805b2714028882113da00b400e881d1026251c40a881906ca108c13182370516006c001881704ca1a0402d835b01de080c538405b902e0d940b981710942040c33582cd123e06bc085806e805b27144108051103e0ae400e805b10390076410801d103202044f6800308a6006c0bb802d099e02640a2402d80a2207c04d88151032007441083690572280c2ed802c8137174440c401d93461e0c53a851d167a2acc28a8205018e021438581130ca22064409893d1366208402889ed00060204229881b0df62f4400d85db1022100440b8a3b08da289c47c8b4707ba241c2ee834f01c603a400e85db0ec2205a00ec0bb02d2007402680710135020640c84cf0102208400d8003018e0fd4410814513da05dc04c82d9103d026604c86ff1075031e4088814810320642ed8a3b184a206440980c710361bec4d1878314ea147459e8ab30a2a02045a987e5040a133c410805107e60fac0898a1110ae24f44d9801b17a2204440a8a2708da23e45a3810901c60f74074816913520134220822707ea0074038849e818f020440c80c70bb628ea063c81b0df602ee5e88b3d16a62acc4d1878314ea0814267881307e60fac0898a1100a229f45448a9103a227f45a3810901d226a4612893d00a613d40b4804d044e147428a87e510ae038c220800302ea26cc5d38811093e205451388f90fd102de25081b305f5020641080511032006c2ed800302ee14e4040881f003e016a038cba7042901b62e8881480a3000c0ba882500a2006c40c88ef0e022a1c17c4051938a205c0a2881b00a2207437d81d115122acc53a801b1366204c49e8b3d102e268c3c18a3b064a29f454889fd168e141423184f5069e02dc0b48b53040a28a408989070446206428e85150ca217744128bd1000605dc3b4881100da16746128815144e04bc09a87e111f226a45c98441027e1a3c11385730989014659e8ab303a22a2453a881713461e0c51d832514fa2a444fe8b47040a28a408989071366204c49e850508c613d4111881b069e206428e85150ca217744128bd10036000c0bb805109ae1da4408806d0b3a289c09787e109622e4c5ce813f026a26a4220807080a3014440c88210036000c4128177102e05cc08180bb0e021c0c17c40bb902e011c2518265124d014640c881b000605dc00d809700a2205c2008760812f204c3af88250d2615643b487a70d2a0be42ce81e70766229c2a284070f7a274a028c817000605c40b98821102220544f14047904a025c39c400b827e018a001c0511032000c00285db102d000e40c85db0016209440c8051000602ec0058819000620943fc8643008e0be2001c8170016206402880c7104a2f44001877305f211e4376881280072d4c40d881d0df62cf44d18783102e28ec19287a906f208c43e687e5151201440058003103201d441285ff07b6309405e8c15188e16742e887e7102a289c5c988f90cf2154c0688a6702722a4420a8b9b12160422063c8190bb6205c07940bd904a17fc40f87e70a6a19fc54286f70b3a1d7419489550e46158205dc9550ee617dc17c4091904a11e42f085e3012102862e8881480a320642ed881b0006002c412801b0ed220643d385e313461e0c53a851d040a311c59e881714760c9453e83eb0f9a014440e8b530df6216c2e88695114e1ef43f28c250bc2205451388f90cf212142e78a1110ae028406c815d014e2e4c2d480b5903e2e9c5e885730ff6233c03189f302122acc4fe40a7904a081c3dc40a19036) (q (ReplayFast.packedGroup 6 0x176c026881700362064005800f0bc2178c0ae81448017008c0198813127a01344d989a30036209440c881d0ba211b43c18a75040a205c51d832507d6147453e8505102a23e4242842108060074007803b1512289c31a8b4916a6185c001802901a604bc0e88c47184a2acc0808b9d026a011c5c9800a807720943b48a870c860be2019c81700662054412804d0036008c3b4800f1032204c07a893d1366268c23688f9144e29d451d8ab307ba2d243c18205064a0fac53e8505090a241c001829703a22a241da853b01a6147421087c10bba04bc02681d1102e23e40018297102624f44d98a3b104a006c3b48c4714ea20640078c25134617842f184eb00a220642f1804d03a2204c49e89b3188e006c53a800f184a20944d18bd100762cfc2588b9d00b2011c5c9405196aa1e345ce813517a226a40318441027e2e4c41d88d7058e18444158b3f0e560ad2023c69f03fd00ee41280970d261432019c5d11031008e01185db1031008e2678023117a021c01d8023009a133c00d8819001e00cc0a2403b94f62052019c82511de2a1c38085ca8047008c408881480172f440054023801e014440e88130ebe20642ac804d099e109400182590036209408d8811081a040c02b86110e06151445680470946008c0fd85370075008e3508023015616ac02d882501920ce4019405b8b5a037c052824480af204c49e804d1366268c408846d00a2133c5138a3b0006003c40c801b081a015c02d8bd11346013426788f91366204c49e8ab3055e2d243c18a75040a0c941f58a7d0a0a12145a98617000600a406981d1151204045ce81350a3a1084201801d025e2cfc0368177018101b6412804d00361da44d48441134629d4409893d13662acc007881d03a204045a98c250b3a0ce43f087d70fb62e4c09f8227093e28ac02387f514620b3a02dc04d00a2003c40c801b103a209434982f880af209451588ee80a320642ed881700a210043b040519196000a026c04d10222052026c8251032003c028804d09fa000a028c81f0dee2a144d688250ee620644aa85ff001e0be43968560809b206403a800e806701bc272402f84b60922015c32108e9007e11b8365142d003e40c85db001e205c40c80050036209400f81450c12069c3dc86ff05f1003e41080031032205c00f881f05720da45018351151a174440a884700ae04340768275145e179407f800f03021a6200fc82113461e0c40b8a3b064a1ea440c800514ea0fac5598113102624f453e89b30a0a007c3db87c1003600ac01780f3003a2e9c5a9861703a22a2401684f51692000c01480d306fe03a46128bd10066205c08184a10ab2000c1c280dd029a260c2e88815081a046c302801900fe05dc26c81668067311c2e88063102a289c02688f9020100be412860906b6069c17c402b9032204c2ac8817104a000c01585d1103100ae4108025902a03b420b881f090e086c086805706a20a6c03c85e5151a216404f887f01f5007640e8b5308dd004e48d875b04e5000e00181751032176c4128c251032000c036801d0c8a05dc40b81030076009429c85e30ba20f6c00988250dee1f9c2fc8507094a01c413340139726014400984270bc213aa009c81b005e207437d8b531032000c5598b3d13461e0c40b8a3b064a1ea41bc85150fca004c012853911f200742e88a270cf2299c38581131422215c03680bd00ea311c5e88c2504de020409c8813136a00cc5cd8109115206244cd83c10d59009640c80030056205c00e806d00ea206c05e83f70a7205dc322803b0126205c0c28187145a18bc012860d024d00ae00181751032176c412881900da0074322802f103a000c0bb881b102e040c01d802b172614d433f86f70fce17e41dd84c70a0e12944ab8071128900ae612802b010226d440989a30f06205c51d83250f520de440c8013103614e447c8003003a01b403a83db182a02f4017881d188e2f44410826f0df62d4c59e8ab30ba2145451380510fca19e40d981b50aa6299c38581130272102c5cd810900b622a2040c01d00da20641ed853901221744028402b9032176c40b842502062064410801d0c8a000c0bb85390076261420d802b04d218ba038c08f0dcd004e00181750025013e0fd81f3139a036a009c8190026176c027401390322094017881d10361a54036801d0c8a000c0bb874b0a6a19fc37b83bb0fce0a7c28384c712aa033429e8012809f2064050804f172620641ed8c2500e2205c47c804f188e2e4c4d1878314760c943d4837900da2064017881b17a2007405e8003167a188c0d480910ba2045440989b5144e11f41a9833f0e161f3431882f10aa604e40198b9b12160422038c5d100a3206c017881d0df62d4c59e89a30f06205c51d83250f520de411887cd0fca154c54488f9188e01b440c8bd1003a01d460a80bd144e19e453380d1152204e420a8b9b12160422027c071102e109400e806d103201d41c2800302ee191401d8103005e207440d80bd0d2a102408d896b130a013c02480510986234c3c880c313dd01c6408881480df207434a86e10f76234a036c01d103200142ed881680b7266c1e08245045e0da4536405184da06f2021c817047a0a52019c075182a00ca01dc1f3139a2202019cc2507b61052017c8190bb6205c079402d9476205c409893d00a5007e53788f90525) (ReplayFast.packedGroup 6 0x742f640279032174440a4017902e005c0058027000605d423d89d90bbe086c20b80ed107a123a014c285015205e424b8103141205d414281cb07ca00d41488295008a136a013c5d1103100761b783ca802f00cc40a4015902e040c24b804300c22222007c645102e05f40bf85d1009e010c40a4007800e2082004c02b01f9001e00180070016008c40a81d7068a205a003c017001600741608007001a204c00188190e76003c1a286590ab218242e8807d0036094c40b881503da11ec216811d002a152400481030116009c22b899f01460a1c25386f904fe17ec4454027885a040c31c4015902e094c00a4017801a204c39d801b003a001c00580031032003c1a285d1004e094c40b8815002b00541b2844f002e0d2a00ec00d1026007439d801a804330ec02b401d8016000c40c8021005200741cb8254803b207c01480071032182400688130ab21f84005857700060d142e88769004e29e440b88150faa0474410842d09460054165836504a6111422b801d115e11fa014c00b000620840078023102a075c26740238ba22062007c345001d00860038819001a207c00580030892113c4e5802910420d14013881d102e00561658068800f2084003800b05fa0e1a003c821002a01940058007057a00344098395103200c440a847b0006094c1b28351096612dc54688dd0046113401085db102d008e00581750531008611b849508f610b446480e701f200841f280ad033e068c03b8291051a214200ac82100ca001c40c804900ba002c25b84b3001a204c40c8031102a0e5423d801b000612ac01185db002a005a02ec5db102d0126005800702ea0a62011c42d06ca094c11b828b04ca077402f8850802f10b41b28253046e0af424a8251123e25ec033830b10a217944648045002d001e40c80070bb6205a003c00d1026206401883950046205432c8065000e2084005844d087e112c216801b046e125440f800d0006094c1b2814f04ca12cc25b828b009221440ee805f03420d5c03d805d05f60c1c27f87330e4e17ca003c81900622054011882100ca08dc0058495085a0f1444a800d1026156432c800304a60d940a78897096612dc145847f0092050409981dd0a6616b40ba8163000e0a42011c00d1026002c1ca801b00ca207c001882110de008c00a838700d310b41b28237092a0f3c44a8068802b206434f801480d310b4129891f12f6043a032c821001601941cb84bb05f9019640c85db001d018e61f846480b7306c61440599692241a02bcc4714b9014e623878e80a3154c1bf404d8a9e2e7201ec53b173900ee3c68100807302cc40c403784f2205a018c5d1103100be0298436802f10d440b40118022005a016c02f103500962f0881880272084154400f801a204c39d800f10310026409855906f6140c00486590c1215243af87690b7a178429b80e5115a012c453400f904200b40068813102e003c00d881d0ba2002c0578559092a000c2f08013004900b6007801b103a002c00680af092a207c2bb801d903e1f843b4860914721fcc3fb881306b615642de83390bc20be4325804b0f9619d445382390e1e007427c4013902615642de864b0c121da43f0835b1472033c02587f70fe61f2c45385650472246c3a3875b0d6e22d449186c30622004a014c8130ab218242288769103e15dc3f0835b14721fdc3f985bd0bc20be4325804b0f9619d445382390e1e159400ec91b0eb61cf449186b6802b1f14016400f801620840ba800b0596210a006c0031042002c007800d0b36096c12b82c103720e7c24a847b003a119a007c4cf002a002c229800d000602340e481cd1042021c40c8031001d00560068003002a00a42ed8818805300a440a85d1103100ce2e888188053208440b800d000600a400540318ba22062016c2f9103100a60188029089a01ac42840298532007600b8a70801b00340018283068a205a006c8190ba2206441088150016008c00e85db000600a443783690bbe256c0a3881500620d540bc84950eb209045388073001a0ea4189802d09aa0f0c1df8974805b06640cb86988047292440b401d8052008c00d800b092a205400e881f000615dc3b487e10c12208451c82cb06d20d1440b8179006200b4125855d042500b62f082f90096000415882410112228a014c0230036007440f869f10321f1417c40238052002c40f801d00062084165881910961f140114029903200144258816804f15dc3b487e11301008e011869f05f1008e40a8817006205e401c81ab070e11dc0768759048201cc2ef8200803b0514267400f839e040c40a803106aa05e401388510482250410485ed108e00dc01e800f096e077c03280d50c4e107c2ed88d8801f20540ba849708ce063c0c5811d0261002e4108819001e002c2e88814801f176c40c400b9032013400d800f104a002c40f86f7003a219c40e883b0d3e184417c401d80162e4440c804d0036003c412881f0dee23bc4d1878314ea0814514881714760c9453e87d30a3a10845448a9103a200b431b87c10aa623e439488d717a2007440e8b5500d21ff455984f50a7e2e6c1db89a90882008c2e88a268047000c14b8813127a26cc02688190036003c412881f0dee23bc0e88a890fc21ca45c88a75184a268c3c68829134a089c24f80f1167e19ec392870e803b011c409400b9032))) (q (ReplayFast.packedGroup 4 0x16411f80510026309422785d105ee20545138b5311f21d1401d801f104e2ebc159837d13521104113880f07b6165c031831500a620b400c83f88043002c41082cb04f9006602d802080232084154800b000e05d40018817004e206441085d1102a12dc259847b06a2125c00c810314120b2c22780110b2e086c20b810505d6123c26e887e804f002c0ba849c803f00f441c804c803b207413282331006007a007c00f0015005e00b88210551005e40c80170c8a003440985591042205c081800b092e000c23c85ff148e1834012864113ae0be440a80cb09d6047400e845908ae111c007881d0ebe1a7c0258687103e1a5c3698351012a0c6200ec819002e00344098559004a183440a847905f2001c52388210016000c24b88170206139c0e18a09032a064c2f7801d0d3e012c40f8439106e0d4410e4015892e205c08184e70386208440e842d04a6093c424882f006e129c11689db017e1be40aa815902a2113c1cf845506d623b400a401790420aa440c8027002e207c0068813102e00c40fa8047000e205c001882100160d540ba8103092e2074129876111220d9422280288063205c0058027002e207c0068813000e125c0818a0902ea206441080030386139c2f78047003b0d5440b8103103a10b412980e1050a00fc13f836106d6) (q (ReplayFast.packedGroup 3 0x3e41082a90012006c007881f0022002c2bb801b001a204c00188190c1a00e43ef88150d0e1a5c09d4011903a205c216800b070e001c0818497001a204c00181751032156452386630a26183402a884e801f002c1c38821102e125c006881300060b041a888410a9a206432a800f08f218342ac8349103a178c2f082f9102a291c08e8375065213ac02580010d0e19b436d885f0d5600b2004c817002e002400288188013002c00388171042005c00e8ba717a2268c00689b3102624f45448a3b0a0a002408184970f0600ac3d487a106f229d40e88a09005e0bc431b84210f8200445c88021096612dc40c8ab309ea) (ReplayFast.packedGroup 2 0x802310290006410800b0002000c0eb84ce800300042ed88188003205c004801b0002001440c40018012006c410800f0552002c40c8645001a204c2ac8387000e205c0818497000611e4229860d004a17fc52382f9102a19040e184e70002177c0658015008211843af804b09c1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000080020000000000000a00080000004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000080020000000000000a00080000004a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000080020000000000000a00080000004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 87, 101, 103, 157, 171, 218, 230, 235, 250] 0x4000840040000000000080020000000000000a00080000004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j6.mp hpred)
