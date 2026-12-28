import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc56891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb2d5e2ba)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140850))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b634c6589b)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcad8e240)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4f01e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbbd702de)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd9dac248)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b452825) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc758723e)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c457891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c678af)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xd5da4346)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac728e3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x1722a453889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xced96242)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x73066)) (.fork (leaf 0x16a2cc51833) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4c821) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbfd782ee)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdcdb224a)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10e1bd) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11f80e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2bc53827) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121892)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbdd742e6)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb024a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da39471865)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x420740c815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb8d6a236)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239434865)) (.fork (leaf 0x17e2f45d89b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xd7da8248)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22a452889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11e80c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12689c)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2d45683d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc4581300)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11a804)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1181dd)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762bc568ab) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x123816)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcbd9031e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x5a034)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x12589a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda1341680d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c457831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb7d68236)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11718d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x124818)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439833) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738e3)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1622a452889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x122814)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15629c51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc0d7a2f2)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdd5b324a)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822fc5d8af) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15222414809)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc658523e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x139842))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1de3ac678af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd55a3246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c434831) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15229c52889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcdd94242)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6a054)) (.fork (leaf 0x1762d459833) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11d88a)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2c45688d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6989b)) (.fork (leaf 0x14622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc9d8c240)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb9d6c236)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xd8daa248)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb1d5c2b6)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d22c454889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x143856))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b724c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e234466891)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xc3d802fe)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x109159) (leaf 0xb355f2bc)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x15a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd2d9e33a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcb58f240)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5602c)) (.fork (leaf 0x16e2d459893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125643484))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3345688d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12581a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235464859)) (.fork (leaf 0x104a07) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b806)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x10f18d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45a899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762b45582b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xd65a5348)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22a453889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcf597242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x79072)) (.fork (leaf 0x1e62d459893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14227c48821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc05792f0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x11018f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xdcdb2362)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc5382f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d452895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11f88e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5563234)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x132834))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c434851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcd593242)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b846))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11d80a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e27c4780f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2c4568a5) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb035e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ca38c62865)) (.fork (leaf 0x117195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2ec5783f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x120890)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b236)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5589b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb155b2b4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722c454889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd159b244)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e88c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb4561234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2b45588b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x123896)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x118a2f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x121812)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x103145) (leaf 0x5b036)) (.fork (leaf 0x1762d4598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbd5732e4)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2ec5789f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45a839) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778ed)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x124898)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722a452889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x122894)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x104147) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc59893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629c51883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc157b2f4)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0x14224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b3364)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45a895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b452825) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc6d8623e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822c457831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45588b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10a169) (leaf 0xd5da4246)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239c728e3)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x1622a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xce595242)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6b056)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x128649276))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbf57723a)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6589b)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xca58d240)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4e01c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xba56d236)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5989b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd95ab248)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22e454889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd1d9c336)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc357f23c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639471863)) (.fork (leaf 0x1a224446889) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5683d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xdf5b736c)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x262216bc2d714d5120e1b08482810f021c533853314dd14ee22a8a728a730a4c14782cc8a6f01f428b8a6c8a0b0a5c282453594c6132432085fe8a63299c51886b08a5f05041d041e794ce04d40f3452b864e16042e685788a5321c458e886e8a4b28244da8a508a47243448782da8a3b1fac3f283128a370ddc28cc47308a1142e46388cf14fd11de23b8a3d14cd141e43c85068a1322dc4588a7e8a0f21f41894505852a0b32281ca6708e602140ee450189c629b227fca6714e6114402e81dc89fb145c52f80cf09f703f407f82ec89f3288c507845889ef202c40782da89eb299c0f38aaf03c513ce0428a67146229ba277c1430d5e021423d81dc89d71f7453544e994d2297c272834b059a095415444e594be0d2c03c80c689c7297c1a5807d018d137e17e82fb059910ee404843a89bb0d6440488a889b70b7417182ec89af3c64794441b88363562269c41b1aad133e20d8d54899b106c6a944bf883635421c6c38d18d912f61c68c6a89770e3463444b9871a319a25bc38d18c90e6e1cd8c5e896b0e6c62e44b38736316a258c39b18b112be1cd8c5687ab0f5462044ad87aa30fa255c3d5187912a61ea8c3a894f0f5461c4425884a2f7a252c42517b9128e2128bda894310945ec43eb87d62ef2205c40b1759127e2058baa882b10545cf43c3882a2e721c8cb8f07220f0c5c0449d87222df224dca5d09dd125e52c84ce89032964266427594b609d2132ca5704c911fe4528b25115111f63b3893e88eb207421dc8cd114510ce31e85870bf910b618d8513102e1432215c0f314c110a66b58d6d084f1dac537441b9a9a00046a743f980f201d21f7c91112260b6a023ca690552011c15843d5986a0c9c61b439b98a631540a1c5a90b56299c0a18a70871f310c5558c44871b31841a28c628017002c60d8c0a8017109c214842517c2108c5e9841b1786102c5d983f9071e0e6c1ea83ef071a002c7938f251685002e0058b50871b0e345af43ef87de2da21eac3d516ed0e6e1cd8b86871f0e3c5cb43f987f22e92214cbf517c9109e5fc8c0687230e445b5831916d90e461c88b6e884b2f541988bd688470fac20d8bc087d7108c21283eb07860e445c88b9317162dfc5c08b7b16de07445b64425882a2e82211c40b175d106e20d841507f22e8a20dc40b176110565cc80031735102e5d3831b17510fe61c783eb17290e3e1cd838f17090e6e1ea839b16e90f561f783d516cd0fbe1f783f91e4a3c8c5a043f980162d3a1f7c38d16b90fae1c783c317050e3e1cd838f16e50e6e1ea839b16c90f561ea83eb1e463c8459f43eb80162d321eac38d16b50f0e1c7839116e10e3e1cd838f16c50e6e1cd83c31e423c7c59e43c380162d2a1cdc38d16b10e461c78b6107220e6c78e8f1b16710e6e0058b4687230e345aa438f871e0e4478f8f1d16750e460058b48871f2d5c1c6ca5b16a5002e52b8b4480130024570800a8713002456f800a86c3002456e800a86bf002456d800a86bb0024568800a800f0024560800a800b00145478006868b00145468006866300145458006800700145448006800300045438002864f000454280028637000454180028633000454080028627297452c8a7a85db296c52b8a7885b7296452e8a76859b295c52d8a748597294c00542c9949e002a161ca4500150aee51f800a854b279400542a393c2002a150c9df00150a7e4ee800a8517276c005428993b2002a143c9d700150a16474800a8507239400542818f06001a13fc781000d09f63bf800684f71df400342798eee001a126c7370005092e39a800284931cbc00542478e56002a122c5bf000d090e2de8006848316ec003423f8b66001a11ec547000d08e62a08006846f14fc00342358a76001a114c539000d08962828002841b140c003420b89fe001a102c4fd000d080e27d800683fb13e400341fb89ea001a0edc4bd0005075e25d800283a712dc00141d18966000a0e6c007096200120e5c007095e00120e4c007095a00120d4c007095600120bdc007095200120aac007094e00120a9c003094a00020a8c003094600020a7c003094200020a6c003093e00020a5c003093a00020a4c003093600020a3c497001105162408008825f11fc004412d88fa0022091c42b00110476213800882370d7c004411986ba002208bc28b00090456144800482270a1c0024111850a0012087c283000903b6140800481d709fc00240e584fa0012071c27b0009037e13c800481b7093400040d784920002069c247000103461208000816f08fc00040b5847a0002058c155000902be0a980048157054400240a5829e001204dc14d000902660a58004812f05240024095828e0012049c11b0001024608b8000811f0454000408d82260002045c09b0009022604c800480e70254002407181260012037c091000901b6047800480d70234002406981160012033c08900090196039800080c301c4000405f80de000202ec06d0001016e035800080b301a4000405780c2001202ac05f0009013e02e8004808f016c002402780b20012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f4e0648a5e819b033452f42a9855229a23e8c31900511f2e1538a68851b001414643a3874629c21d5c3ab14e10ea61d48a70874f0e9c53841918322298a0c5c18b14c5018e0018062830f061c531418d831a298a0c7c18f14c515e6193857883c3078453341e383c6299a0efc1df14cd08ee003823a83cb079453342d185a229aa158c2b114d10abe1578a6885570aac53445fb8bf6298a2fac5f514c51f162fe8a628bef17dc53147bf8f7e29a23e1c38914a10b6616c8a6a859f0b3c53547c190de29ba3dec86914dd1ece4ff8a728f5b002452a479f93f229ca338c69314c914a65008a72899727f453944ab93f629ca078c0f114c103be0778a6088a7114c53944a38a5229ba24cc31b0a190efe004849887730ee41df8a7c807b0c9c33881bf0af21684533403b807a00ec53484cb14c5105625584a3185230ac6108c1f17f2297c0828c09181e2ff420a8be48947128c5fc8bfd082a2f923ccc22d04251e2e70985b51c291e163758b070ddd06260c48a628f070a6c14e82cc8f03228c59088a88eff328c3228ca486e30dc4166448f8012123c24c40f581ea2982260c3190f16139c26047078e0e2e32371c6e31dd91df63718eea8947128c60a46e18dc22ee2364c6c917911dee534803700ae0aaa3bcca6d0e9e230442347759d8e3b243ba842114e11dde20e840d14f91dd676389c71d911dce6e082e51b851dc667b86c719f11dbe709887f1c2916e638d85b901e11db60428a608ed729a415480ed05551d563d288a48e93194c0db83130e8f001417647419a661c6c698473f9a0a341c67b8cf919d62af4671473d9b821fb46e146b18d62299a156c2ad14d11ce652f80c71542031239bc8b9116a29a414882a88e6b1be437547338f4a228a398c14107511cbe534872d85622a4c156472b827e1c4453347299412281c53f47258a1222a2391c87b10ee29fa28cc51914e5145e28b871f94be033c54980ca8e3b10640ae83ec8e2f1e5438ac4c70f7d134652484d08e27071c0e282cc8c63169c318470f867221fc53642d585aa29aa384c5e50bce0b6a1d2c3a514e1178618c84c0884717842ec82da87d7299434d8af90d2d09d65358a6f14e20ea41d080eb0ed209d21eac81710260b6a1cdc99b11fe19421c7cdc105e2370a1c6c8a71652228a005c38f0e120e341cd840b18a20f540058be507d62fb45fc8c0080172fe42118c031832002c61947098bd231ea1c7cc8f191a1c2463e838f18fd1c262058c4d096a12f4256c5e918f1102e256870909463064205842318091c2661784a31826302a251c40b17f2300220ac39117d1102e1c883eb17dd0e4625187090e1e102c20a870707211c3e3708bba8e131b245e5470794c22e240298b8a8e0334fc0038d408dff35e40028d7a8de7361c3d28d888dcf393c2dc8e4c8dcb1b9475f89b11d791b9653486e51d7a26cc75f46e594c63af42038ebe8dc73ba43128ee6894b3c241c48f0a884b3c440048f1288470fac5f984250d92108c5e743eb894a1b8c37083ea8dc71b245e646e1976a29945db853714bd17a663785e918e110a653786e11ada35ac214827314e11b865358d6b0ed235b236fc1dd14cd1b762a082db0f2e228a36dca65141a1b662c686928d97299c2d387110d711b265e28087178d1aee18986af86620bb2356ca73141a19944ff46ab8e9a213a353c98d164e261a34fc69914c91a463c4899b13150bde17b87ed14d11a3e5328a0f0d290ef674e83bd1d3d1a0e4978b1912611a064228a6c8cf71a44532465b837229f232cc2f905e60bb232bccf719f21b5c5324651930e2c244c7445788ae29ca326ca6b09b60bb4022853c8c7729cc516890513f118ce47d88fd05b518965108a648c3b1be437e8a5f14c600e4064460d8ece21ca305c13f03b9181e3cc879f05b502a61d983b505d9029e05380a905990e1e1c383850599181653582d505b22a5c53046038ffe201c1894145800a0514097828c8bf329b44258b19109917ce26d82aa8be3211c53645ef88ce0db422e45eb9d3a255474f45d59126225c18945d393361e3c4c344ed9192235453f405380a613b453545cd9056228a0fbccf703ee33e22a0c82b0a8116fe2e5867f0dd516f63c682da8b7720a43c688a48b73234c53745b7903a29ba2dac88f11120c4a2d9c95712b229fa015c02b14bd16c64368a6e8b5f242448382da85a70b4c53545ad995232fa07bc0f714c116ae4278a6c8b5321cc57788708b07172c2c185788b3f3b441af8ed28b333a7474f895b12ba0c4a07cc23101f1165e07c8a6081e7298454e80f28aff17244c54087810e29822becde51bf115de72d835d1cb915d64e689908adb3bcc2b64573959e11622b8c6bb14cd15be535841905a515862b08efc8adb158477d456b929e253453f4569928a29c22b3c5d1131915962c483128ac7199c2bc455b9472156a1dbce9d076e3a7a2b0cef706c23be22afc41114e11576340867f05b5148e29189f88ab7169c358454f904a153a2acc67d0cf60b6a2abc75d05b515562e8898c8aa71e1c2a145518b9226422a7c82305b5109e2138a708a9b298c2fb8b010be9152e5128a2b14fd15263ae87d683db33dc0f68cf88a8f29ac3ec8b1f0fad15163a78a0b1255150e40e88cd1159150641482da8a7f268c2e489cd0f12262229eca6b05ae2b1c16945338f22) (ReplayFast.packedGroup 6 0xbb23dcca6904c2100c15447b78f6e1ee449548df8456085c0ac821291bb29cc50588f909550156531876b0556062402a812105d9230601781730fa10d461a888c114d922f6480890305b50d3645e88b9069a29b245ec8bd14d1093645c88b514d2297c1fe80390555092e125824d0fe9211653688b50be11c0e2e286f90de114962ed86e8871322ec1c487030a49210e52f80cf15361f4a420c13f074120fe03d80ca8dc33a84370483d9cf63a4a41cce7b1d1d133e7378e43099d20ce70c8e2c897f12fc70448319bda3822412cded1c05208e6e38ddc885310a46d848199b3636c2380cd9b1b6d1bce38086f2902333f4688480799fa345a3a4c4d719cd1d066688ce68e4f334467644b7896e32fa17cc2f919351bfe6418c9a8dcf0be464a46e599063252371c6e50dc6211473846e58dce39f2371c6e3099e210c72246e38d76210471746bb8cfe20fc70d467f897e20f470244bf897e20e46f744bf896620cc6ef44b389421d046e444a188521bfc6d944298852128425984bf1ac510a62148d9c894317a425088311a5117a62c188251a25160e2b1882319fd158e26b881919d1135e26b881119a5135e25b8807198112de25385e91955129e17c84b7192d0fe618d801309be0fe217cc4af094e32120bac17102ba05d439a8a628053003c0068319009614e401442f385f21fcc3fd82f30d75135632581af0e9112762eb88f5064e168c2c2856289270c9c481867f0b050d6e39384d486870d6c1a14277892609da1c8c391181e12743728c26895f0e4425784d71821167e2cf86e29097212c371484f8b3e213a46cc84b109d235e74d8eac91a73a6475648d19d363aaa465ce991d5522fe73b8e88914339dc743489f9c721b2244ece111c4d226e7078e269133384471248979c1e3892449cde51bf522466de8dd2910736fc6e948819b7e375243ac4cd1b4d106e68e841a90e7347c20d487199ea3422437ccf31a1121b667a8d0a90d7331c66e48699992337a005c00b196d21860058cb4872321841c88bea90c32f9c5ff44259e02109225eceff084912d67808f04895b3bfc782440b8816327a24fc40b1939002e205800b1941105624f8c868817218425684bd096a10542058c4e90c3127c6454855893e3222212cf030849158677a85608dc73b94371484f9dc61b8a3becee10ef9213676f877c8b3f3aec2cf484b9d72167a383ceb70e0d212675a87068dc33acc37048479d621b82373c8451cd91b2672586c889a7392426945779c8e15dc3738e548aef15dc73148459086211472086e71ca121162bb8e5e908738ac420ce17107f380441ecdeb1073376c419cdc50e8336bc37fc4291b3113366b484cc8977359c25d44b99aca12e2379cd61096510a625f86f30dfe357c2148d6e8dff1bfc6be46f38de6362a20dcd2f083512c669684b0895334ac25447019a4e128225fc831097e1c0469287411a691c063808d429063343c412ccfb1047339440ccccf102332f4403cca70bd3324c25bc4a7190112be612849c894f1b942f484b7095e311c61184a68bd317a463946e5981a135e5f38bfa87872dec1e144a596f20f0a212c4d7084a12947874425884a3c5a26bc4d70dca129478646e5884a3c522cfc59f1d9e1b94762459f8b3e3b62383c7071d9a1b9476147078b3e3b5a370c6e11d961b9476046e18b3e3b52364c6c90dce3962364c5771ccd134e26986e71cad134e2bb8e64899f133c3738e52899f15dc73044cd899a133c2148d76899f1bfc6c244cd8de6364a25dc4bb099a10a46ba44cd8dfe360a25dc6f31b2112e625c84bb085235ca25dc6ff1b0112e63798d8e896712cc25c84291ae112e637f8d7e89671bcc6c6441b883612cc3a08d3c89671c046a544b189a612c43a08d3a89631c046a444a9899e12a43a08d3889531c046a344a1899a12843a08d3689431c046a2449f893e12ec20a8c4b0965127e2f48c76893b127425c84b10952312224ec5e918e90f0e25086c90dc2127c1e1849d0e0d164e2c98a648e7700ec52f437d86fa23dc5384359920616143378578854f38fc71e82a71c7a0d3471f42a7917229b2064ca6106b229ac46f8a6e818f29a452f80390192031c1538a990cb1047e193816d0276047a288c0010f2e1d7c39d450d8636144428646a794da2244355469b8d4e26342108a6a8bfb0c9c1b58125023d01d618d809f010a01d22c8ca63133a16442fe469984aa29b43a98a0b1091093e000825706d2093a004c00914a910ce2198a6283bb299c1ce839f03b90a66148829908ea29aa28dc51b14e5116e334842c88ab299434d8aeb0d3103de539845b15761152079c0f301ed0276198809c88b31164539445188a229ca401c45b14e50e861d08a708d731ae453346b58d6a299a34bc69714c91a5634a8a648d6f1adc53346b38d66299a2ffc5ff14c50ca61948a6c9003000439d435f86be27a23ffc94114e11ff64a48a708ff3250c53847f786c2291a3fac93f14e11fc64a38a708faf1f5c535449587121252065c0cb14bd1fbe4358a6e8fdb21cc53747e9909229b23f3c001049d1f964258a6c86bb0d7447647c78f8e29a23f0c7e114d51f663ec8a6a8fb71f6c53547df864e047a195c32b14d90cb61968a6c865f0cbc536436386ba0d8a2e0c3450b811f7618d8074818b031452f40cf819e297a3eac0c714bd))) (q (ReplayFast.packedGroup 6 0x28bc29142738ed209cc53544af872212bc5198c0894a31c6c38881e492ef29a43e58acb055d1dd61a680c911591b9e45e8906896f1dd474b88d7151625da1e1c9d31922297c1e18bf90dce16b452184b693af1dd44eb489f8eea25da425c77510950a9e153889e899f294415384ce8dc31dd437048478eea211a371c9d314a20a9c4d083510dc63a4a2bbc2a70aed21564e988548de70d4437944b986a212e22c1c9d31342160c68b44bb86a212ea43ac35110e9127e4e9849e882b274c20a42f99342274c17c440b93a6102a250c9d306a2268425044299342274c1a884288e93274c4d087488ac7274c4d085628cff26841a889d30cfd12ce4d089d306a212cc6ee4adb9342274c37345e993a626842f44ad19342274c2c18d109583274c4d084b6894f274c4d084a6895f274c4d084ae8723274c4d0839089af274c4d084d719d921ae005886a90d3002c43444bf93a60d444d084be91b31dd446c459f8eea167a427c775109d1c1e3ba870690931dd442448bf94a222fa450ca511141134e15384d28d930a9c71d86c8957f29447394abb94a239d20c7c13f0fbd05be0c48027031d05ae0b5816f05990ec61d88a6e956705040f2417782ee05e41664ab18e7e332c66a4aad9326266453f4aab8daa1b44189424b8cea19dc3888a710b4e092c16d85db03b618c2548c0cd1522032a554c7e9162a1f92179cdc105e6370a553ca69005e2462552ca6905c600d41574aa38d36263454fc9c514e114de29b8a64953329cc33c8a310f3d2a4e33c8a66951f299428a86d30cf52a3645e8a4d05b52a2e7538ea90bd63a347484a899d3a3a7c543c96312ce142a542c9a113a6129c3bf85ac91570d344554a8385be0b8453e4a818f2629ee45a88a494f336b45358dcf1ba229de3b98db51b2a367a53acdcb1b9a1dcc6ca881894bb1584426856d149d296e3598b0b0d6129664aa83c714e1295e4cd898e94ab1be45324a4d941621863a2892a8017274c4308a551922294c526800a94ab127c0054a53834e31f2528ce69070639aa4e9cc430b2631123bac77514d6273476449a18786297a1a8c9a113a629a2153ca5f054e0d445344a4f9e0e1092526c4150815292e03480670195292605181651445291e0b38a4588220fb2521c77f18fd290620883a08083010401587d092d725ac4b48312947f28bc4828a02946730840828c1e940328043f8403d85b616142118a6505b618cc01e49499292299a511c04b1425288647c8a02942f27343eb4a13805a1f42508c41307d9282653189af0b1a153212cc259140f09bc3f34a0184f21fd24ffc45f08b90ba617482ec8f7b11cc22e443394c618f42c3843315c617fa040c08100ed0026515800884fb18f418942358f7a09f43f68235062527f66f88e071c3927ee532869515ea1a5a1c8cbf9072126e65068a64894b085c4dc8a648787129401d83c293f3372c4f9cd9f1b6925e674e896b1d3d069e65181a7194925664bc8a6a8fd729ac3f5895893d725f4189459d8b3a1fc4121863893d329c41d28ac70751279e73f8e908d1f299453682370a2a1a3a4f2c4ad097926f631885a71379278e6518653194927866668cd493bf299c2cd8639048215c24eeca670b361ae41208638939308a418945d59c26175470a4237847a08dc3f24009939200224edc9a3130d1f6e2d582390be106f60dd81bd05990276041809c89d729ac3ed8b1b09d52766651864b1949275e5388e8d076e232c74a8ea712ed274e6ad87511ab90ec6516847b14e10d4671e83511c7d0ebe1d883ae938f13ec3e9457b8af615e24dfc5a7138a18c44dec1fd0c7126a635f89a89373163453149b58a260b6a086c5370fa903ee27d80fa8217308460f810b021a0bb24d9c57905b526b6530822f01dd26a63628a7e934f382c710407780ee1f724d0cd5b04c63572138c2710fcd09f65358a6f0eae1fb413e87e0932f29ac28e831313171d5c3f0497d8bee08143e2495992b229aa4bdc9c50c6125e63b389c30fc11c3e38782ec92ef23644248561109a12b42b684bc875f0ebc53e49718eba1d0c47d880092df1b0c189496d934617244e2898892bb170c2e382da92b73354675495992b22c6c53584e1139a13aa4acca6b09c227343ed49578a2612624a9c51510a1252636185270d6d131626285e0928f299c2cd86c10d710916122823f0d71082e3a787bf04161f1a4a2c3f70e39250e536874f143e17c24a0c671046e1a7a487c8ff121d1de65368a1f0ef1098e3a9826314d924fe53483fd00720aa2150c2db0bb61782145c28b0542262249dc995131d24e637c89378b8a1bd20c8ca6303162aa40c8492f94c61dac470818a8bbf177c0b386e8924f1ba458186ee8bb7176c2eb82da923f058c16649158b9e172c16d490b898e17821b5c36b06d20b321c1c91514e60e0c4858a70923717744e6898492330aac56282ae908b29b42898a1f108924464d98a62908b29b43a78844921f24cc498874b0b160c4a13dc93104f624aa486c8f311ea0b6a483c7431001240e37c85d10de90dc6479837091ff25444a9831286fb0df41bb88f7941a12aa03ec07d14bd14462e8899d13210dc63a2851086df0dbc1b848ed84aa1f9a475c1c303820b32474c21704461bba473c257059a04941ba81c102761f7a472c38106fe0b32471c18715620622470c19f0346) (q (ReplayFast.packedGroup 6 0xff401c817f14d60394538829f12c624ac1d4875307b60292072c0270742039417687850dee02ec27687330ef51a3e23f868f14d627a408b86048daf1b5c3358a648daf1b5c53245378a6e297a36bca6d14c6058c40a83270f0a1bf452f86d114d22a0442282da8da3298c1fe81828c2f298c0b188b514be29a401c83fd0312299437e866b0f0918164b5800305d9009e534803907fa29940b183db004e1dec05d87848be71be448a86ea8aa719ac5078a0287a312441eb8a64814b29a41e8841114d611fc1a68a5f008e0294176454f87ae29921e7ca6d0b5621fc5374185804a29b42488443087211243d08184879b28b4537438b925a2bdc49941858e8a05340a888bd102a0c9c45188a5100222d452f818501260f742a28a6e830b0614046859307161d8c537438b871629c42c9808d116a29a452f834d14161d140a68151117a205419385fd07fa00e40908a65151a24b40bf866b053e29ac50188d50576142437b87848717298c1e6838b13d20e943b08a6a879b05340a8899d1519061653483cd07fa298c0c28a64879b1f7c53483cd0ec629ba1e6ca71031e1cac5338679124e298c4748183807206220bfca69052217ca094c129024a298c53286f90cd6283c338404380860bb2096c0030625046605583a4814b043c089872c804f048401c82ed021e044c1564025804e0f740bf80250922121424584430872112408c802707b60f740bf8025092210c422184390892111c0528025092204b401a8a5e825b297c1a5812d07ae2992096ca6314ca19ac530873904461e12052c61714be0d2c5328a6f103a0c9c506812d14de1b5c3ef8121014a0f34531412d85da060c08780e50226045c19483a515ba2a042a7411994d2181453283cf0cd6000c19387df07ae298c09281270f0a1bec37b86fd14be00cc05d81b1036a013c53780c5103a04641a6878114fa22942a985bb06c204b43c98a6b0a160b6c4f489a511e21b42302ca6507ae298c1e786048dcf1d8c40046dd8bfa298c3818a648d0f283450146178cd629921f2c475119a0c2e3ce86dc804f05fc0128491088610e4224802707ca0c2c5328a6307ad15163b1854483c3299c0f28a9d03c118360288a60879b2944381430b804e29bc40e87a5114a0d345308a5f14ca19ac185875b00661e1437e873886170f343ef4027861629943358a6302c629bc57980270f0918163ad87de804f006c52f80330176009a2e0ca69069624fa2dac78d120d15163b283a087e30d2c570430b8ba229943358734804f015c013830b05560c2415643d78cd61be43c243cf8126060a1e6c093030629920bfc025092210c422184390892111c1eb83d102fe298c1e68a650df21e121e6c66b14c90d0e38d82311526249a1a0c8cd0c190c2e40e87810192233453582d30c0a2984022830a830b19ac37c878483071b5c537417f921e0ff453489b107e20fdc1938a6502fe1b5c537417f8fbe060c0bf8127030a2994001834114ca19ac3c286f70df628344f889ef125624c42a287510e860aec194834d0f02229423f879314d60b6c36889e912c61b9a1a0c66b0f0a1bdc52f86fb141a007400d800314de2074501878111e223341d48a6b14c204b439c804501fe04641a68063114a0bc43c988bd150e0f341e78343068221642da888d0932142c34386490b820d7c30f86170dd1243e532875b0fbe1b5c537475b94ca19ac57846e78a1629ba368ca65141a19ac487850f0da21a5236bc08d02862834335881d15d2280c4788a710e5604fc2988a670a5a149445e402587b20092368ca0d11e2243c49582290daa1d0c24c8a510bb61ba22e6c045059d0c2e07282ec82df2b9c53240b38eb216c203ec5c50f89009603e8491088610e4224830b15ea124419380b3061601f421c844900062bf424880b3087211243d283db07ca01f41858a5f14ca000c3ad8a63004a20ac24c85cd0f0a021c37b86fb0dfa05bc0468127024a29bc506852d0d2a078455586d70e96142c4d2895f125100965328003064e298c01987850dee1bec37e80bb02de013c0128057011a049c0928a6f141a207423a86950f02032416886d10a4a0b6c3b286e695fb2bf452a8a6302c6299437b86fb0dfa297c0b78033011a049c09280bb009e009402b8a0d0d2a29bc40e87810192233416b853d0da229c4292854e95fb0c2c3c24af595ea0c2c5798a6495eb298c52a86da95e7058c5788a0d15e62bd4501881d14dd2be6388852495eb058c5748a6e95e71f7c0a1832713de24044788a710e56063c3588a6714de14b429282da95d328c45168ae895e3048404682ed14de039408b8a0d103a0e94576c8f1145a280a2a7c8f10a9d2bae388870295d329c40c78a668eb729543c246d194de298440e8a0d14a216e43688aab0dae021c2da875b0a1616c44d2895f13de24c2185c66b14c902ce0598a6914de0a6205dc6f90dfa062a059ca6906160c3c03e82a914be00e405d80b314c6299430e8ae78cd61b6a572c13302c61f7a095c12b076a0e62034c42b00d203ba417c82f0a6e0cb22a7ca2d0a9e280a1d8cdab14d6372c6e6873d1b2e20620dbca73076229bc40e84ca80df1f5403787d2835f328c65281af036e0bb2570ca6904c20fd41544adf8312026c0c5491187fa244256eca6904b60ac2565c101020629f23b4ca630b1a26742fb452394e6) (ReplayFast.packedGroup 6 0x16344ce892a89ef13dc4ab468f94ce33843b8867d99d63402257ca5f17f212ba31cc8b514d1185e50689328be707dc0f68a7c813b13ec04e40eb874203ac1d445c78c7a166c31c45bb9376272c391455b8ab6299a298ca670a5a19f429845b79036207c16d458f8f42206c452456f903e14b424c454185f609541478a068a4b05e40068297005e029a291c10102060ee427d44ed9a0e1cfc6708cea884f22d440a8a810b760b6a1e8c0c90b6e1e021e6c81514f5029e16680a70fa10cae2e384c08617084468642bb8cca148a13accf7155633e2139ca63042e062a0d8c30b114504a61398426822729a41568ac3055502ae53483f502fd02560478842812706c40da8a7c811f027c05082cc804f0d1c53e4025804a2074537402591f2111c2248439088610c42488025012a297c15d8093025209d44dc8027137219e45018a3114dd009e055808f137202ac23f8327004e164c046891d124206341958a4d10762a342ae8499010e1b7c38d85dd0dd1023e276808f079a2992047c08f053229ba047c47f069a0c9c0138a710e36164c046808f022615741e844ed88fe0d341938027011a1b7c04381130aba0b6c24c8537065a116c53242678ed6099a1e8c6dd124e1bbc4958a63122200e43b58a65055602ec02b82ec815729c42c9808d14d60a444f480ab15b2151426d82ed006a13b40c68aa5069a22a406483d089db0a4449583d912ea011c1554275965e26e4537881d14ca19ac5018a2d14dd099e3bd82ec84730d34454416395763a0a094ca5f05761244094866b14c904a63c28a65024f1be437e80e594c6058c36840938576297c04a8025064e124421884470ade024c09380e513720c9c133859302521edc49587a9053e26ac45288a70a822054536834b105e1a5416182750a49039611c854114ca061453181630da223a40728b070dd50aee52f8095004a1244218844714d215bc04981270b1e099c2c9812914ca2834495829f13560aec40e8a6e85772994506878114060aec276458f94d208e440e8a6e89db1e1437b850b14dd09d6386850b14dd04a61cb81290655091e37d89ab0f8508e62488127088615bc2248239141a299211cca0314ca0f5c531816315d229ba093c0930872110c248856f012a0c9c22489f513de1e041238b250f260b6c0938a6b011a23c453889e9082229bc055854507420bb4139800312d614842d882390931091e4fa878113da111c21c8443086200942b78095114a22ec1c5853709da02342c988f10d2a19c41238a6f08ea2a1c13a44ed93de024c22184910ade1124093427593d229aa093c8f109da29c2049c4470872110c218802514be15bc22488290f1a16ec3c088b5065606344808113100229ac0938a6f04ea050c046809310c62194538818f0e561ac22b7c66b14c9157e09f89e88a9f29c420983a08a8b0f144aa8a7089db13b40b18a6307ae2992276c3270fbe063c0a181170e56299c16d86b10a5a29ba1e7c0ef154203c21c5c34d116a0cb213bc5931251099e0c6874f0655025647c809484cb19e4131ca311405049e53785450ec6157a089c79710021d74537409594be124413b809502260634532812707ae298a089c277064e044c2a084430892098c24883d714c9098e531816314ca19ac5018ae914dd0636131875114d1049e09281271259025613b8113004a124421884430892111c04a8447086200941958277064e044c2a0818d088e10c4012832b04ee044c248826704ee044c0128431088e099453284ed0b1e1be433583270a820f3c451426794d222d42dd855d02521d3c1c5418d94c60494093892d0e9e29a41fe826714de0d3414c893e812b02541eb8a64812b0cac193854114c6185c0b188a508fe1f7c3d28a6b012a16ec2ae8a0315d229ba04aca6314d200e41fe82ad031a025426d432b94da0cbc54d832a89db19ac2c786f9064e15042a986710a260b6c3d088a5107620044318a6e879f19c428987a105b50f3653883cd0242153c53143cd95ca0f5c5314277941a299213ac76314dd044e0898a0d14c9044e01284910862110c224844714ca19ac0c28a6302c6297c0898125024e24b44988b1714d20ff41318265102a099c1a6893f053229ba133c8a508fe1e942768a6a84cb29b41a5832e830b05340a485f28227044c40e8a6e822f1cac292411394062ba4537410f80a215ba023c34d1149009e0a483e514dd0096012866b14c9009652f8185004a29b440a8327004e2a0416d8a6d102a211453240278922009c534804707ae2992052c04501e5011e53181630da203943c24027814a06140128a6d0922110c21c8129022e0d3445a8a5f14d2009c1eb8a64804f298c01c8027021e044a013ca5f02420bb453483fd007205fc2c98a6d1416023400b80470ea624b413288f104ce09dc0138274822f29b4505808d102a045c47883cd1405045e23f8a6b1152032445287a514da29c41e789e90e9e045c05583d114d1044e0898976808f29a4023829914dd13b653481210072136c15643d18c9a2982052c025014a27dc4f689ef14da205451041298252049453285130be6298a072c6fd14c902960c280250922110c21c83d10dae29b440a8a650aa602945168a6e814b29b440a8a6314ca154c15d8a0f0cd6049c090808d0d1e298c5328127024204940468163069a22d445b8a5f14d2)))) (q (q (ReplayFast.packedGroup 6 0x26b6530805113592c5e47e880a962b1dbc6ff49e19a0a13b43b889e09627151452c82ec96170d341a588a5102a29b2555caab14c9277e53389df15de277232ecca30cba3292584cdc10ff6370a582cd0319961d0257ece791cfd181652c8604848725f412187c4906f1e7427387d6906b20dc41a892a95ef22d43c388ac95c7197c57547d989c21fec3ec4aa38bd63a8a1c7cdc11b860e3c1744a4194162bb22ffc5ff15c61f12410ce9d078a3a7a355c34d116a24fa1f2c14b02920f9231fc63f0c86142a302c5450c09025e533822d03c6025c36f409994e2143420880990755030606080c305510eb620883ac894729bc28387ed0a4e128a2a7c8ff0eb21ff2286ca4114e110f653881410a9d035e06b82fb14da29bc3cd843a879b020c07a40d794de035c516890510420bec536855314c9035e06b8a60823329c409c811885b31484286412f94d60b6454b82d481b719341a684dc81af0f3452f8a650cd6036c0698af714d61774534844705f629b421e844f09f229bc41080d101ae000447c8a210d5628945158039025e101c57883fd131a27541d089bb02860d6416d8afd08b504be5348a71055a0aa416f834d06a6229445487a3118e219c27b82db1016050c1d283a103c204bc20887771546001c55643cd8f220bec53683cc96031bdc38686f08ce726544dd89908cdf19bc33982da95fb219c39286f70e1a1bd2355ca650cd628845158a250bba29b453189030df216344ce870d117e18f43e2897d0c8609f428385090d552bde537882114622bdc53286651441180e6e086031b852bee535841f00a20b3a57bc2fb14da283c5324af586a6009a579c791079928fe3328a3e95cf2b9c53845438f36150a578c42107a62632574c79b08752b9e20f852e880f101c4ce8a629373348c1118d20881726e42058ab71931102e2058cb0956f328c6528ab719212b9645e89b295b316343a78acd92522cbc495426b84d61f9a561ca630df21da255fca6907ea095c154452f94e211cc2974abd8f2223bc4e2899b13210da60b483689577297c1a580390e710036047800c8cdb19b453241a1834a068453e4aa991f215745014a9d995a1dfc54dcc7f0dfe298c6568caf034e32443724a9394da22e43f24a91945e19945068a20857700040a88713037a29cc15d8a66951b20cc70e8e1f0ede37fc4124a8b939a154231eca630c7a16243e2405380a62982094c12914dd2a0653885a7138a1fd2413c82714dd1fb6537850706261d643f6482d905a24aa53dcea30e0d28f63d087a30ab121c650a87f690db21c44368cf719f233bc6718abd19c1288e506892a93ab1e8c4c348bf94ca28344a048a18ad629fc50a892c854f0a9c45f46c98d9222fa25cc6c9114112a625484b8893f127c65849b9881632ca45fcabb117d262e55d8e84899b15dc70c8e32897712ec1a884cd1b5125de25d8da48e0b12ec6d145778aee2afa269ce3709a5108621089c514e111ee5378a3d08f6299a210c42113aa29aa111c7050446297a382ca630e0a29924b8c17b12ed108e3198422923300544c546dd829a05243d186dc89ef053c27b409d804202722cec59d14e11dee0a8877a86eb20341ba447d88fa29c20dbc473036d0d0e1178342894b0484572421d842e087425287c486d30284511425986d20962460c78f12e11cc614b88c08e2f1c5c53443f994e211cc398400d801a0fe2488c29b13711506024891086ff0dfc2a0432b898e0caa46dcaa914d9147e331850f0a3e1262004c8db0011172e33385810b9615e2409c91914d10dc640983708dff215437f483f907e297a4aac66312a9257e4af8a6694b7296c53343738f461e8416d436b90120e0c1b9836b14e629c45078a51945a14a201ec03d14c9293e50784ca949b28c42654a1d823a29f250cc37906f60b32509c66b095513d65188a2d09e927d6539838708a513d627a8a7093e30e1c3f345a98b5229ba4f6c74f14d126e61bc8a06935738d426946078c0e29aa026c04d0fa1108e16d84230b42198440540cd94be00bc066498b91ca281a4bbc8ff0b1624b2405c5850af11dee0a6880b0ec61dea4afc22d09e91f0e50e87c28b2b1d644df831281ef28e407b8a708af716542bd47bd837e1ef21baca0f0cca098a1b9c37306ea0b3207bca3d146203dc1b38a7292ab144c2b74927854e2282490c7110f46177433a491d8f2229a2488c0a102b6284a487c5eb14e1241e17582ef14f923c62538ac10b5a069c64847a987fa2a0c089433f867e29bc3b78a6c8b2f39e46f98e0d1c4238d43d440f594c203d454b859690cb23bc4e1851090c73874419cabf1c6215da3d4c4d315763a0c4178abf0aee1ea471846758cea1ba2320c9631d3d18e614886390ea909f6320827c8ceb19dc33a82da8487090c189433f9c260cfc70a410b8042007c0858a5e905f39e473f8e9711ae23642b08a4f0ada2134545884890531d4c3c088cd14dd1ede50c87c28f5338746fe8e0685df37041778dc28ef718cc17ac74510010bae6e18dc105d60bd43b2ca6b0e7a29a217bcdc1159a370a177c2f705de29aa3b0c833099d1d6e4518753904229ba3a8c7a10e1116f63c985bc8e7f29ac466898a8e6b1adc57d86b48e6729c41da813913d11cb62db82db0f42228a23ec9c308f91bf60b0816505991bbe5488a5e8dbb271421189848daf) (q (ReplayFast.packedGroup 6 0xf4c1f0872f14de030435583e314d60b045348773057a105c6d685c11bce24fc1a98347023a365c7148a6114661dbc6fe84af10aa102c4348b791922326454e8b7719b621b42948e8b14e20f7c2f98a81037e34345328ccb1816106c2a98cd5078621d476e84ed0e4e224468c8d010afa12c468a88970e0a12a46dc89f91b9e2dec3e88df71be2382c7038e211c3a26ac41986c913163a5446b884d0ec2209441188190de620443a08ce303aa07641e74a8194be0f4c1f0872f14de030435583e314d629a43b984171b5a17046f3893f06a60d1c08e8d971c522984519876f1bfa12bc42a840b10d22de46488c99153a2ddc66d886d0a523a2c53883df167e17cc686841b10ea22442be889714ca154c76e8a810e22338c5588c0b1a320f0c2588b3b0e0a34546dc84a91b9e27e43e88b7b1bea37c47058e071c4238744d588330d92262c74a88d7109a1d84412882310321bcc4088ccb0e812a062ee88a50b1e2dcc374459d94ce1c4451c859d14ca197c5404b8d92fe22925b9c7a3164d0f8e466879b1159030653180c107c60304531852914ca1be45b943e394ce1c445c640c194c6177453286f9171e29bc5328a6117221c6c5318a5f0df20f4c1f0872f14e20f8c1ef842115d229ac15e82c1079e021c22d8b930146084c06080f297271e14333837306392e465318a7114ca108448186690cce0dcc18e4b8f94ce197c5be4b8d8cda240c5324b8b916a1e444574b898ee636522a9c905145a154a5c3c81910452a065338a710ab6149c5388a390b2a2a02331c6610cc60b6a5c2c74d126914a62948a6e822b297c534872f0e3e045427d4b83879e2982509ca73141e284a36cc791132114a65398a71145a24145328a0f0a51168e5328a1f0db107d667b81f519f114ae2d1852a97031c643d649b98ba219ac375484d9d163a044dc8e91109915e62d085788c7b298c2e4899d0c792136754884c96ff1b3c53f4a27944e29fa5bec7110de92d5e2e886ea863b23bc288430186020c744014b51864e0dca5a7c66d037e1baa57ecd0d168d29ee6488a7a93f336b45358a691b2e1dcc4fc45d98bb2168458b4a7b95b629ea551c1f505d929064cd8789132127764068a40939327743658a0113921ac253dc5ad1486165a53acdad14d636846da8a74943b3a9c7488a7b14b904c60988b56923f1d3448f49e58e8a17c2325c64b0ca60c4a4ebccf71a0100fe4bf84aa805700ac01f44298852208a4e9c7f306252136383884f109a15842b689e4937329c47458e9115452686426856c927b0aa4156811b143923c620b8a828d7729cc22f846d08b112be5f284ae896f2d444c584b713ae2bf22cbcb4f17ca23c22bbcb510b2d133e49e8b4f17ca15da1a8c93d17ca2d3c4dc84cf06a226844e986bb1c5920be5a8882e87872f945a783c2950b2d3c5f28a84913f2d4444f46e3927a2d3c5f289b90dc5208e49e88228b072f945a78582912724f4449457d927a15f217ccbe505f110a65f28b4f08511d265f28b4f0e91158e5f28b4f0ac519fe49e8b4f17ca26e433f4adb97ca2b6a2f4cbe5169e17a2568cbe5169e2b42560cbe5169e2b02253cbe5094d0e465f283908b5b2d3c2d644d7969e2f9426b486b969e21aa005cb4f0016331c66f44bf927a2d3c5f289b9097d15865a885608adb2d442b64b7b927a37825bccb4f19892dde5a78cc28fa324f46f1451d8a3a13aa01fc03f0fa1200e53988031572114a5bac2c101e52dce33681bf0f0925be360896e806300c401444b3824a1f7a250cb4f127a2f94250882316a612ca52ecb51109e29725b8cb13066225aa546cb511cf220c471189ab02c62a344174b6f800e29f25b6c99d0ba2261a0c1c99b14d2101c4ce818314c52dae539881511b92da62c28a2296cf1e6c4534b658e82201e40384a896bb298c01c8b5c96c729cc5068a1296c32b243e54b5f811a06225aeca63024a2d6e201818896b3197c481413382662d5e09087de96ab29a420187ca96a736ac17b8dac96a329bc5a88a711dde28ec7784b519dde11ec778493d9bae1d4c6ec4869969e331443444ed99e213b2363c14308f624f44f4410f821e29aa0fac6c703ea299a5a7ccb90cda32ea558ca6719c633bc5584607829629ac273860695a729cc5698450809f013c17649c79d2238744e34b4d806e0b8c0894b4b806e05fa3cec1631d291e5e3cb879d05b52d260e581a911fd254628485aa8aff268c2bf491f92a224ca0b4c169123d2d1e40886f2968b29a4176803501552d0e67b81f119f119f60fa8ccb19f2335433e4b4194be01ec1a586ee967f08b40b382170146124410947ef97ca29846058a33094d16c653785b116561fba400c2db0b6e2002303c60709d52cf62578be49677335c6758b049673202453747958e0a36e23c7c78f0f2a0b6a569cad308ad2c9e333866905b51a06536868116521fa258ec569163a1fc2592ca5f01fe2c6a591c66b0f0919666e086591b852c862548d011a29271e4198e7e865f169c4a54073865201cc19745fd827e17f22bbc9b90aee274c1a889a10d7638ca254c9b909511bce4dc86f2896326e42584873937221ca20dc9b9083512864dc84a0885326e421444b3937212ca4d8ca5f15be271a203c9b1080e29a21b7c36f07ea0fb258fc46509292c6e52f80331085098e40e8262963311ec537881d1405) (ReplayFast.packedGroup 6 0x1b9448c8cdb1562298c0a38a67015a10340fb8ce319aa33ac68084b10e0a36e46e789211466302c2cb8741100e367c6da83631be238342398039055a0af416082dd01e603f427d8acb035e07bc09c852903c22c242208449085e3b740958a8c8bf322a442c85f895a329bc532842104772cc45d68954835b06b411d4aad94ce08c4281467d99c6299c5cf867d1609296e5568ca2938f271c751465799ee33e432b86cf0a1528f674e86051d3d235e5188a2091270dfc27282cc90e713f42f8464b9946192c65247f38fe60b320f2c2cd06fe37f46f38e0b1be2388470389ab1c3a0a9c419818b131607920c5ce79059a0dfc6fe8de71c1637c40c540fb94ce29a418d8503010a18cc09c849b0e5e0b7415e82c101f51fce1bf8a071bfa379c2238e0b1be23b747108e07135638741538833073b262c41781e59d2a0edc75388d70fe5009e51e8262802702b41ce839f081a107453481e503ba01ac26d81ef03d2009a006c013002a0032292c011001e149225dc8730975106e20d84ba90eb21cc43a4561883621d225ac561096912b62b084ac8fa31f4444949718fa237da490c7d11be9127e24f8b788817102c5bc44b19a3612c248cccaf16ed136605184d88577053415d48f5969a29a23ecc1bf167d181e0a486068c1b1f6453542d3919a29ac064860d05a520de41b8a6a8ef707244b846618f4224822ecc0111231027600f809c83b323d40ec45c38cc21762014c0a1005115ee58e8a70894b170c2bd449b880e2bc21bdc37b09490596029849a8063059401846f397821bca05ccb9701711aee2ee8bc88cef299c33b852d0e22156a052ca6101fe029226cc2171769131604282cc84d31364262419b84d21f9a0ccc223042e1baa05cca7111de02e20cbc15b02ae0b320cacad10de5062e7108e0716e103be3bd870881872bf458440b98842177405c879b130902e653580ef14be06540cc819b032e29c45348a63007217742108bbd130a1aec0c587a5018602e415682bd085528d668688228b1f299c51c871114b513de388865f0de90f3e36f806b03c9092e51a8b8081df29bc5e58a6314e217745348bbd14be00e453782b5117222a445280c90f461e9453082ad058203bc2d78a650cd2116c4aa808714ce2ecc1e740ef94d2297c5318a710bba2ef401c82b514de22e445488a50f4a0ab4160858f179a10845378a6914be298c01c82b5049622e445487a5055a0b0453087a3019229c4051822d01de29940438b2709ee12741b94bcd819229c454d8a6497972ba45354bc98e22197c3744bb38e3608b43744a9b94c21e8c2ee8b27093a1ba41b9871b08b6021c1e7424b94e2299c51c824a92b33404403486997662cea2c1cdfd1c0d15762ae89dc8953160c254424b94e217745338711137e092c434493d919a256235dc421130a2ef43d282a886d729a4201836b0d7624f2084cb3d15362ddc63f8a63167634042cb85f31842042460f4b7f99ee33e432b8b7e816728e44b7850701652f1e2d68726978b1d0445585ac9787233441b45f991720d2c2fc4bc199962b425dfc8b50f2222b243fc87f11b52ef620388ef15e12eee3d0877a94b7169c52d478f8f1e2cc25ccca9b16ed2dee6e68b7a8f1f266c2f285e70f1e2e625dcca5f007218743e982170de12ede1c1836714252ed637e879896bb298c10b816116b92df62ee8b7c97671abc6804bb1859a06f40c74baf8696379a4fece211b6a26ac6e586c913fa12da33ec5ad000a19f40d741079842041c60f4bad8f461e8421140ad94d200e41a98405056900c60568030975708bc109420184021ba20d1c0ff0346018a434ca6714e2177438885a710d120461a2838e8d5f1dc46714599933623bc4c643cb90221bca1e4ce9d1d3e16641e583c90d5d07de0f681f7004d2a8e67b8cf903e22a8a5d4c23101dd2e9e043845a93fb2dec4fe8832973f338c6808b05173e09d25d2c79b16612e8e4c58e94902329744084ba19156158a0ecc66103b12c266cb8a6914d636b43b98b8693a737046e18b0913a52e7e4f185ac87632dec17b83b0973b36d41b14b9b84221ba25ccc633131d2e5e45a879111492d6e531803916b52e5668c84b097273a745898e9e97231c24319898c971f32b45bb42b5856a0aa2598c989166226125c6c40711f226325b9c1610bf92b7616e8adc96e326ac70e8163106620ba556c4d519492a7648c82cc86c7372c5bd4273807209ca173c2e706c50ad615a87ca808f011c1544a958dca16b2013ca691506009a540c0c9057a22a41a6859c804f009c2ce428d85ba0a3253ac5ad19ad1fd609487f494bb16b43a0424b849626123bec8470adb1df42b64a57955a263251fcda11b6927e66e58b7b1be1272653a8b7a9157328c65281af0662192a434c9c914e121365058a0290473454254480b8b5a335c675403794d200dc17182ac8fe7212452e473f880e26322cec59d14d117a64778a568b4b27e45bd459d85622a5415745298bd21bca257ce9d16e23a7a1e9ca5f018217742088a6b0f3629bc46683d314c90f862578a6a87a70f4c1f088ab127e0aa439d8ac2895f1fcc39f41d98b4a202a060ca5f07c2030420c8a6b0f3629c42108a6f07c61aac18e8a6280930124050873083ab283c51f4029805e00a2060c5dd14e22af453785dd14e2297c1f0842101821aac5c6859d14be))) (q (ReplayFast.packedGroup 6 0x140c36f8a7108ee1fb428a8a1f0d0102ce4be80b282db26740e482790ba2299437c858d04ae106456283ed02da2984047817102e609845378809128a29940c6897d0166299c324836f010a070c1a287dd0a0e14dc3f440b394de2024532865f097a115437881cd10f21a8435185b10f8202cc094875701922bec538427994de29a43c888b5101222920e4ca6f14ca1be40c68419133a287c2c6892912562cbc2e888450e3a07244be85071012092433689f70cbe114c53387e907f214544b5424994de20243e282a512fa299450f89410d3e090c4b582c3049209e41fc8a670b52233c28585090f85211653286f914de20240c6899d14ca163450f892b108a29a445a8a65143e26742c6892b0cda168c2898716908b29a445a818d11f21c5c229884482e705cc4d94a9b94ce08c451b444194c20adc22084da951b1c2c37846b5826e0672359c6b30d6a2c4453346418c823a7238bc7170c6521963cd88648abb15743cb4a81968e2c2240bc56b12951c565348b29102e0f542de871488a70c841828452946f299c23981410dbd28065338473156527b637c8b270dd51c761fe871c8e631bfc3bf8b8e86df298411880510e620a4420c825d06de13ec4ebc08501e90f3653080fd079916265388137076a27a2076c0df01da04ba0e4c1c9039a1624121892886df095c1b789b382da0b32132c8f904c9263e33586f90dd5254e4068a6e896f332c66a84b714c9251e2658b370955084610886ea90fb3404258485f880e23bc4c745698ffa2bfc2b448118e122e923f7ca5f17f21fba3fdcdcf0fa11fce5a3877114c91efe39e8d9684e709cc53146b189222054539424593da1efa114ca6714e2169c4de86b10d7208a412247f1975a2cc23d6c71104461bc2198c38f0662180a3ccc85f12911a3e66a868e8e4329ac6d68773173912d64678a370e421eb2122c7f1140209141894425896a10923bcc79113111b0638980e68d5f021c5c1469b8cda19ac228467d838217f2324c625141e200a0c5ca670e22197c0c54647900e1abc25445f9896212ea1e9ce1d09a5039e05180e6818325dc6dc401380260f4c060459b9022180a1e9c3d314dd15de0e1807487a70f4c0098411085e29aa110c221163d062e533859b0d82062a2b8c87d12a5157618d83868a37176c4d944eb95de15c21e9c3d3002513863898217042512f632f896f08a912de3938868895b087c5ad42c18bb60b0416d440d94d613843fd84ea86d7070428d43018386146a160c4e70e2218c215ecadf05d90ad625684bc84771aac52f41f79416098a0f2c67d13ad062e2b88aef128d0586323864914fd042656a845281f700c41bf871281cf085c0ac8baa81730e4437240ad9b9e2482050cdfd1049004e5cb8a6314be29a401c8421017229bc5748a6b015a1074563840d0026282c47c82b50bba099424d869b11722cc4533899913261e943d187a114c21cbc2ae8aa905ba28945328779057a028c59188a90dee142a009cedd1c5231fc5fc8b3d0dfe298c52f8a690072365c537876f084202e475780e7082a102c00580ad083a107c2068773192217743728b31174a24643d287a30f4236b466d886d14ca332c593823b19aa299c6718ab114c2302c67581f710ea28cc08488910b2e12c43a08705100e36e46cf8a791b6a1f441b18971113202845338a69042e06fc0518031045a1e6407d816103ca3a340098bbd0e5d02866868b47161237cc7068e2113561b240508a6907060d9c24d8a8d175e0aa2050c301013e028454086e90e360dac0e0818b03ca100c746872f05822a6a1b5ce290ede37cc7068e211356298c20e80ad081a299c0fb847319c6107c6488a690ee63b7401c8d9718fe146422c8577159e100c1b58de70e5e051c41880130cfe387425b43019be6383476e8a690602100c2bb430194c2103420e80ad1dba29a401c82a90e5e0c0416e82bd1bce2b2c27d85f915191de65338473159613ec1e0813903de0e9422681e0896f133425b42b588420ad42ee8b8c857b0af45ba40e787be039a2fcc45f0255033e06787d3108614dc3bc442f919a2bda1cfc0870d790c2e0228062854f383471041b394521fda0a3cca303663292073c0e7172d03ce0e18aac81cf17742108af114c2365c63f84150816002c5fc8b3d0dfe02e420f8c910dca246466d886d15a22ac443a8a6314be29a43b98ce314ca29bc3b78a3301e60c2c5748b951b5a302c38288910b2e36e459d8dcf10461f446cf8db506c625c444c8211013e028453384731c5229a42108eaf16621e943d187a115022c9c5cd871b01ce23941cf813f1d1a1fca073c14701ce1b7c22281c11539051e3d087a511ca38a454d8b831d1a021c3f9845b16a103ce5318a5f015a02e42068ad114ce11cc53480390842051c5988ba50f4a1e8c3d08ccb01e6365c63f84150816002c5fc8b3d0dfe02e420f8c910dca246466d886d156221d453487731b5a2244531814714ce297c056840d03ee338c66a8ceb1a0212c43828db91b9e1f445198e2914ca29bc3b784211d5e22e41a58de7181624842cb88990e82201c6cf8db506c637c47068e2113560a9c21784071722144c22d85f881e70ad42ce8bbd09360af416082dd070603cc27d8acb02720f044f44af1974a29aa220c083170510be53487731b5a365c63f841508162cf437f841f1922) (q (ReplayFast.packedGroup 6 0x1e4c2088143075604bc52f811b02460a8c0f984ff14cd0dbe506825514d2094c05b80b50cd6298453583d114de0a7c53880990822173417641f3813a07ac0f98a7c854719ac16d88bd0b0a146a14fc81d15d90a265378474850f2984506866b14de20745768a710132104452f807b05da011440e83d106de1e020edc0330e7102ce53288f9085e15c412b849114de063440a825514be00e43358a0b07fa02dc05a8001140628ac5128b2304461bec37b85a3053e22e412685bf0df2088c059843915ae19ac0fb8a67087a282c40a8a0310ae216c42e845b0bb60e340ed858912c20a242d441db925a185c2c98585050e0a8c0c482db07ba076c2d883a08b7f16fc34c45e38e1a1c6439145bf8a6e1ce453045b1828618da2d4c60d0a0d0a7e2f885ab0d1620d414f892c8b471c8c4a84589929a258c5388411075515c65798a68885f29bc21788150aa62992217ca6f102a005c00a844714e22444535842f14be29a428286ab07c513fe388853080d301a453944d784461be455d8a6288672cd44c3442b8bc605ae4e2898c809b05ac026442799aa2ac467889e087f329ac466879b0ece1f5a1f8c2230cda07e4375439d94c6297c534803900de24ba1c2cb3d10aa32645c78cd709ae21a4532434394c6171421942f18cd21262174c99d130d0b4e0e1807514ca14dc03c8942854b16144da42818ac6191a13fc4b709610656671819484f329840428ba8835f29846058a3315b506460d7877f14c5013e0c88adf009d07a61f88a6883a73a341ce8a7082eb22dc3db416d87fa291a035c16907fa0fb2032c065052229a445a87a5114a2024537406988e614ea032c1d314e62994032838314262034537406583a629cc532806512a607a2032c1d314e62994507866b0df201ac032841914e205d413c8a7103a629cc532866b0df201ac20c8a5f14c201441a183d11706021c4a9816d12ae11ec2c48069014616fc213427994d20fd42e883ed1372084435884cb03fe00fc23d88a5071a162452f834d01921cbc26d8a4b135901a65308a7100d210ac07f84fb047702a413683aa83a7074c035806514ca199c3348a6f0476074c5328a6f0cd2199c2de8809116a229211dc80914d20fd42e883730476011c39d8ac281c7298421580e309f5092617882e8847b2c24412410f8cbe299c24584710d35038e08780e3059d074e2e88a650df2074c24886ea83a729942c6841900d60db44ce86f9128a17dc50f81d314ca05d20e9c3ed07ea29a43a788b5098e1e443e381d304fe090c28a869d047a21444048a6e83a724d431985130b4505be463856a80d72674532806b14e619ac37c816f143e163447c882d095501ae2e88a6500d619ac0e9837714e2277453741d3933a2994035866b0492074a035c06b133a0e0c5308a65143e1634495874504f2197c3338669164e299c18c8231070e0214530805106e615945c18a5e84f3299450f83830b1a0ddc538827914d20e1456b8a610df225041698a5f00921b0437541ab94be15945c1406b933a0a94530805114ca163437c82490cda197c533823100d612440d58a67083223bc538852f1402050451b826d0ae106ae3e286110dd901ae20c8a65054a092433386690cbe299c1408a61046219b4028858d0df21c743e288ef14ce106453883f90a5e28042398141146e02c4136826f09fe01ac0d5457180d612f20d5c17305da06ac0ce4281943e1634534874f04f222d42de89290e2a0fe41058a6f0ae225aa124ca65143e163437c84190b462504289828104921c7424881850c6509264be824106261d344948b2f04910a0653286f90b46144c534874f116a1c5a124ca65143e2504121828104910a964ce81d38b52299450f858d0df20194495868304f61d1432486670cd22c9c11d8a6f14ca17dc3e2824303a60a945478515071a229433d88cf118e22dc2d8464994ca287c2c6892b0e9e29a413d86830df22504121871d09222d5a11dc373047622922d8c6cd14fd16a64048a6e85a725f416945878afa225a2b2c0c9071912f60ae847791c2067222ac3690599114e28985a288831be42c687c48877145434e44378d5e16c21b7c8cd059d082e1058a68863b09b4176424194ca161c3e2824108a90b4e47f8931123e1592161c243126109e64d78ad883e30dcc18e41e994e619ac507894683cf29cc33c8a4c80cb01945398a6f101a2994539866b11b905b6539866b149d01960328a6f101218e209ac1e915050196532818d00ca0e0c1b68a1f0dad02ce33589dc80cb17440328a650df202cc0b6825704ba297c0f8866d0cbe2984024858d14ce29841188a65072e287c08f82cd011e079c042867b01ea14dc27d8577026a10dc36f41f18922299437c86ea83cf298404281c301ea13ec0f881e682db29bc032880914d2299445a816d0cce19a42de88a482db299424886f90dd502ce0c68065016626740b641c98f2e10ea0b6ca650b1a287c53786f9125224ac5978a71092210644bf8ae9071a1bb45ab8a5f01920b4c38d8b1114c2299c0288afb07f2296422040b394de20245348b9680cb297c4ce8a650df210640e485d104f22b141f6817104ae05cc18d816d14c201444a2805d00c209840c680b306de08c409a8b83019201942c08373071902ce1f6817114ca2b8c5334065868a01740328a6f101229944be80b30a0e) (ReplayFast.packedGroup 6 0x31fc63e8ab51949168e5368a5f14d20d2c461449794be00ec24b448194be00ec24045598b4629b217ac75105e9037e3c480de85030a0453244a983c212a21c2c14b0ab107865608384809b004402640b194e2299c09c81e1016227a2072cac101c909061208a6283ef19e40fb4617903a235a2bfc36d07060d9c54f857e824723cc091442b82ce10aa2efc2910e3915ce1fe885e84430d3c1104301860229ca1b5c36b14e5092e4e7824a8aa720342a9418f870207040c7445194e615cc22844ab94e61ecc59684aa8baf1cd4533436f85fa0dba127c28f049d01de04f807689d7299c27586b886d30a741b444f589ea384a2e6c731173116fe5288a728b63007400c81908b53008c00f819085eb179c38485e507aa0bd22c4c9b7127516164d185c9131115de47c8b628ae3238c531455f89360aaa2acc5590af1153e2698e1d1c3e1dbc6f488248a9317444f64345868a1e2a2a1c421131914c653d82108a3b14743d2871d123914763cd8a6a8a3709540b444f394e20eac55783a680131c6400441df9cf213ca038c07100ce077a27fc67f0ec113d670a833f0e1d13ce73f84f28353072c0d48a71138a153a279ca711d1617ac50e44b381fa20fa22aca6b139a1472135c25304d5114e12a8910887b0ff40894309861229c221cc2dd055e1f2c3d28293080e10c419641ef89f607bc56544338dda2c34374443188662622217c99d1336298c01c8a6884e7298c1fe827287bb23e45b641e794e620740f38b3315310f6e532866b14ca163437c88be871727c4166436f80f215da1a0c58d141a24c2127c26f049d0cb653888e5061309b457342d38ba2276a167ce0d113a249c46588d9084a2684424829f9d4e3a540b189ab0513160c711428788a6299213bc99b0ca108ee5c7877f173108466488a6318fa1dfc54a41b1910a223453f416b94e211cc2af412791de05aa091c7430dcd00060008a630922299437c89b881db29a453580ed05ba1cba08dc76f1bd1045e538823b05d9045641c86e081d3297c01a80ff0fa503961c2882281bf0fbc4d18a8a8197088c08a40c5919a152205ec53714aa19c205bc66b0d0d02d61a08a6e8003000453240b385da136c136812e811729a41fe801900362d2a000c00114dd01b62c68a22804b297c0cf88e109f6003603d86ee800329840068a6b103a124423f808b0cd601b438180b5001a29ac40e88cd092202cc23f834d14be022c53480390cd601b4381800108721124550808f11d206c4062802501ca14dc038808d0ade078205ac34d14be29a401c83fd0cd623a414c85df0ed626c2059c06d092219ac2eb86e88117003453588cd103a1e02036c00d14d6233440e87810922297c534800114c21c6c58387110116023c0068a6b103a19ac23f834d016600040068a6b160e2984388871b0116207423f80b50a6e0d3452f866b017a01b40448a7081671874375406d94d200e41fe806d0cd6000421c8449090a122c56b80b3011202da059ca67027202cc281816915bd02de27d852301be1dac1ed83aa816b0d3452f8a690072023c33587d50331022e5338a5f001a29ac40e866b088e10c421c8449004a11fc07e8083069a078c36f808b00e202341c586ef14d2049c108400d89220004223844914be29bc53080cb14da03a4006800100f201ec05b400d828620743358a0d011229c405a8a31001a299c09f807e816b280c480811b0cd602245388143103a1cac09f81170a6202d208dc07f063615dc08d82a281d3032c5368ad7092201b45378a61103a297c0c6866b0002111c21c844901d205a403f802509661f7c03d8a0d011227a43c286fb0dee135c5348781150e266c13b411b95f2299a074c66b063601e4006857714ce2be405a40cb8922112452f8a6f019629c4530866b088e1e141eb822315e629a41fe80390bba1ba45e4871b14ce03a404f80770aee140c042813901ea02fc0bf40e994ce000421c844902d201fc3688025011a020c36f40cb8cd6022205bc02500ff1e0c22a406d80da29ac03f80cb14da02dc52f40cb80fe0d340368a6b0002111c2188a5f016e0ca40398079004a1e0c166836914c102de40a86ab0c7101fe03f881d14dd01fe5308a5f016e1d5445288a90002023c1938a0d0cd629bc3c88a2106e61704433807e816f01b4535875506d212443358001088e17745e486e914ce1c6c1e68025059a15dc3b682d301ea02fc49f407f88b629b203bc07f00ed02d650688bd140502ce33586f90db501b603687a505110036279800c80db297c059806d0b8102ce5368a5f0d56150c537406d8f0e29bc23a400195ae124422380b314ca000403680b514de233440e8a6d14be17043c040b595ae124422380b314ca000403687a514de11d2036c017002a29ac3c18a0714de20745368a5f0b821e0453788c7119e19ac3c286f714e228b440e80b5160e1e44482867300d902d633585dd0dd10226506829e80db1ca45014001892229940598a6d0002111c2188439089212142458ad7016a02dc12a8a6900da29940598a6d04aa29a412980b7016a10e456b828714d61e1c537847480db01b412a8a690f0e0a22036c36f14d628343358a6d02360c24045808900da29bc40e829f0f02298453880c90f0a104411182cf019603a427a8a20823729ac506866b065a0e2c5308a6f103a0a7c4528a710a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3447c881d016e28ac5128eaf14be29a401c8d971c521e142ee82230df61bdc3dc87570a1620b4392873914da37a403d873b06fe39e430e8b2517261d72103ca630df22d5a0eaca650cda0224537403d86ae10741df4027804e20ac5328a0d04ca29ba013c03d0ea219b438886f114ca1e8c3a887a106e60fbc1c2868d004e29ba01ec449089e10fc226843503aa1e4410386ed063200f2103c1d514ca113c3d28a690b42081c53745a194e21764127818d0f460dcc1f785a106b225cc5b44207903a2a4453241d58fea20ac532844f038e071410382cd089a19b43d281d514e20dfc536869f14dd1fd63c88a6883ab28bc2d3890503aa2714536837f0fea23b2103ca61040e297c014879114d100f63d0803c8ceb09bc0bb45fd94e209bc57345fb82a205242ee86748beb17d42fd41bd837a17f4166468b94c605340a489af098e1a2a479c47b145a1142471c7e10dd1123e0e68aaa88f308b4208835708f2123a46ec37704a5235e6d68a6b0dca22445c4870483bf3a2c46581de8c17299c239860a809b0b343c1802d009914ee648877f114114662138b9488af115c56b853a881f23ac28c44098812103c53e45318a621d02462cb2712711cc63988a690bba1cfc40088f4918717744e289909107177455e4345868a13d21e1cc0b14c2297c51983c28a3729a41a5836f0a3624fa41bca6b0ece274441b47578eae384a1d9ca7104da0ecc2794881903a29ba10cc219090e101458f46e59102220c5a98db88bdb298463f8a6318160e445cc85ed0dca069c3f785ac917f332c21346e598160e445cc85ed14be28cc1e146b5967a1b92012c0250d6a003245ec421138a27340758a6b11c21a1a39fc9c50bba1cfa0f2c1e51045229e3898a3511d61252450cc99171d1a3e5ca84b10d1e343244fc383130e26441bb8a9e8bdb299466584b7104617b40df8d0c910b3b742268eda8eab0dcc2d787548fcf0a543f346af8e2224da2d5ca6d0b5622e43574869941a06dc538808914dd1ef61b387bc837306e43228a628ff329c43fc8b350ffd219e4e6879b13111d0e148874290bf09b416b485d939a2e9242dccef1a09215e4b0896514fd213631982e8908f1ecc454881f06e521163c882768fbb266c3ee473d94d636ac39e8b9c8cab29cc0df825285af29ac16b82d108422002327cca3194a193c32a8a7e8e171c2c37a483f870e177a41ac255127d20b61a58a6d069a205445446ad945e1ab2403c80114d10cbe4e2832e8bd31e442f44555933a15522b3c99d0acd1b664cd86d890031e941488b30848729945068a63133a09ec37c82428fdb164c2b847e194be028c53047dd885e101c3ee8a688b7f16fc539475d9bfa36b44bb8db9110229e42be89211c16227449388cb1c4226ac0b18e951d4e21242cf82b50ada211c7518e911cfe20cc70e875d1c0d0cd620383fd131906c67098e15066a2dbc0d8420384061f8235ec31312de149c35e47df938a07c23eecb610f81094e539847308a1066e129819a8d9b0b6c2de86cc8f87384c19a8e14855f0b7415747c1880e10bc15447b99376264c4c647b78f36246a3aecd9f0eb91ece4538b2b11491e7e2c68600887329a412d84388f271e444cd84308edb332c14041d98bca0762240c48114e51d763908df08eaf06c470a474796861d1c13a47558bba27144c2470393461c0a3a1c3f514891cee534834b00721ee239ac3f508320fb2295c667121214aa254c67919961d0459e85cd096e299440384a903ea09d400281908bc31e8c2f046b986ee1ae236aca630df22822143ca650df20a1a291ca6f1bfa1dbc7038e211c3a0f064d588330d92074a1ddc52307760f0456544d5994a328c67b8cf903ea1b5426a473194d20ff414888f48e5722ec4d4457992ba15e2394c58d0d151c765a3800383ea000a157c25b055d17d658185f483bf3a540ef404f869a11fa00eca5f14c6006400e8033009e2c6a38bc021001919d63888674825f00840118a6b0522136c1368411025d000e3b8827514ce000c5a182ec8b9f05242de85ce8e071e44381471594e228e43b387fe8e1f1be45be47038ba210c2376c71308b915a62b48a708d1f06fc24aca6519961a3a062c0c514d5086e10d84948dc30b6c3ae88008a2318cc288448191f2120207eca5f01fa2d0236fc78b000613d236dc809177d1ae61fe86b88daf22cc4d446cd8b6e048a2adca670ab6149c51c85a713be26f418988ff0eb2252a35cc291148917b65338ce10ee22d922d1c9cd06b5120650684aa86b718cc520410994e61c4c084406d935e01b2164c3fd0a0a1a02142ca6907fa00e43b5424594d222d4122420d850a083416487af0bda12042d1835b118909ee2c6899d04f51ac6539846706ce01a2357c7e90a6e1f522baca7108e60d9c39943db8f3615d21a0c99d0439090e1ed858d04860d0214fcdf11c1a227449388cb053e227a2dfca2d0b7e2c3c3cf46a3906602860508e1e8d431c6c11784328b9f173c485469f94621a7a084ca730212115a34fc80d11f2213234ec5dd024d1a662e481268d17298c48a85f68d0f08c4028819c801b297c27d800d05d91a0e0e081c30f051a060ae8a108a632cf42984679950a165c531447b88f629c451d8a6e8c932f0c53546479526063415446399466298231bc6f7114118760478a5e893f127c651840b082a) (q (ReplayFast.packedGroup 6 0x2922fbca71082217da15fc2bf17051fbe3b78dff1c0d1b9e0a681510552063448686e68ebf29ac3af820283c71c6c38881e287f3270c1fc47638bba2612380c7a5069a2292356c9c51106201a329c6ad199a109a2facd9f0ca516d616d85b70ec616d2264ca5f14c228cc5fc8c0b1a1a298c3bf8c7d14ca1bcc5718ce284fb298c13e8313099217d225bc36d096d0d0e53186f906850e9e6d08700874729c41d18ad5074d0abe1578a688ecb23dc53946599d3a259c74f46038c06274c534877314d50e3e1c786590ec914ee2bb853b18fd1fb65c380a110651c0e6488702859f29a453587730aee173466a8b4719d62c2459085a50d2e37cc74682ce8edb02b43728b531b6903e6530808500a213ec04f80f88d3f29a416e869e855b29a454182ac8d6f29a416e825d055905e60ca8b86808305e402046b38d6e188435942018cda1c6c10045778aee2e3c48c8ab70d69074e73c8e0b113a249c7468e0705120b3c4d58e9d1d3e25e40e98a590ed91806665860114c91f4652e89588c032c84300877119c629723e0c2230fd91ed623d84730ff91e9e18988ff17091e3626d803510251db641986df1c391d765c78a5307211d1e52e8a530b990de61bc826f0a1909ce538841109e5026e139809b0da11d0653388eb1535182e0e0860a882b298c4d784148883110453141eb844e07ac04181e28e6b29cc24886548b531fdc44588870625131e2d48330882b131c20a4729919a29ba393c8cd103e228a390c41309791c3e12e828c8e0b1e6c50b439187222e3c48c8ab701711c0e3768c99123214ec63f80b88dff16b453a877f18fd146643585188bf317e4205886d15621e9a0c1cb3107d2060c4c842f98dda0be2372cdd112411b866e889708d9f37443e846979b9e25c2346c9770dc919e64bb8dba8cc71c1437246538e0a36ea258cd03096118066818822893f127c66c45ff893e336a005c49f0015102e2058cda8bf3102c00545cf8cf21c9a2e6c6790e8116b633c8cd68aef2cf437f4567967a21521c8c3910dfd07860f0876c8977197c387440f881e29ca0dec6fd03790a1e3318286896f0a4439a44b38f2e1b82140c1e1050112ae1c385fe892b266c3e0448f95ba29a222bc4b314bd0f0e47c8566848f286c12343498296173a16cc57714e50b4e40782d884ff115c53942198692086211dc17b091d05c659e885508160f0c25b81a702e231fc5cc868d0fde16b4367827f097505c625b84ab07862fe459e8855081605c453986531b2e298430e823b19b60b4c35687d90e06171429f89a30f2229c45358779113e1732169c17114e60f0c25584b714c22fe459e88550816187411d868d045e028c0ac82170ca6365c25d85f90d1e084c2488703134617443c88a710ef20b4c1c1886714d612542e6ca6102b211cc0a0845d117912de5fc8b3d10aa102c63e85cd0d1a29846058a330cf21b3c25b85f889572fe420dcd0d167a21542058a6118161874519823b0d1a12ac20d865f172a1b3c33c8aeb18fd0f0e59e88550816324464c823b0d1a0f0c36784b70bf1165e2108575022d048e3c6881b024512ae34684aa882b298c37c872882e305c420a85c5131d10560b88d0d18fe1054205800b19963364436841b172a109c59e8b988a3321b428c44ab88361c845ca417194c223e40b84211898e18020b8ca0d0cd605c41318a6e82e3165c605839110aa102c3298d970e8e299c67186970956059c0b8853b042112ae11685970cd61ed450680a30956085c3ae44ab842606fc2558a6e8423084466d8ab1167617e23dac6531b2e165c3a387b5103a29ba3dac49116c51e9e5ca841a8ebb332c4358c0b072221542058cd910da1dfc63e85cd084e12ec25884b70fde16b228cc51908351d1e2e489a30f22261a348c9cd0d211c8666d8ab08b2f302c5198c7f082a102c1c88b990d1a298c5fc8597096e1b3c2fc470b8bba2172376c39110a91b3e66d8cd709d91ab65338ce10ee2216a32ec1f50b6219743a3469f84ba1cba34bc00b10da332c66c468d8016336c4364653967a2154205800b199633644368875084e08ec42a8a61181628cc5fc82f88c3b29846058a3305f117fe539838314321ab453845f58bea298a2fbca7106ca0eca2b1c373132106562b181948bb317fc53145a194de16840448a648b4319ac53243ed87ee05a41f645798f4e1ed44564235840608d20cac7f3032915b6536873b14aa298a13cca6100a209e22b0c5090a1622b2160c9d10581146e37b86cf0d2d045608a856c88bb2984051822d0799113653080a3014910fe52f8021003e13ec04a443594c6096c1fe82bc883b00ec01c85f687df237453943bf94be023c27d807b019902866f4883101410ec632f86f70e15080e10187d6870b328c65285b10ca612ba1abc72107620d8a143c2db0b0215e2132c8fb14ca18cc5938286840f115c000837708b907561b18b7b16a62062013c66d004e299c0df8a65040e29bc13284490f4a0754538879114d2009c53381bf14ca070c52f844f087e11343368411130625fc4ba86b900d61ba43758b0114c2146c12785d904de1c6437d8a6f110229b40c683ab016e283c4998963144a1562132c02714ce06fc6868b3d10aa102c6658cd914ca11243d281d50f421e8c2a48b9915622e54005886d0f22365c2b085ed0f3607043368a6114e2) (ReplayFast.packedGroup 6 0x5600a8a691106009200acbf90ace039c5338771034e297c30e8b8f0186042c530815b1466302c3b98171004a07642f5805300be36b446b80911202057441f85df002a071c44288a7199634342e680c1168e1fec4e4869701420c6c1b9805b14de03bc10081aa814337a46f88e0d0512227444180a08123039c533805f1c52042c01281d911de19b40b2802514ce024453741658346266c3c885e90b12075c4e08a6f147216d42db8164834733840d38bf914be159c30e8b8f14c229b46658cd519d605c453387710186235c6f4857d1d5e36b40ad8a3318161dcc01c88ef0bd619b46cb81df0f2a02b453780891dba068c2e681c7038a07e410485390e7e13a20d1ce791b2e37a45368dad0ee625642d2829f1be23a2c706828906fe22744d584b90e26058c686882f168e1fb20b2c52d114622942eb88c70e550246404817503b223bc51c895501de0dcc4c38985132627041d887230ac2253c362887080bf039c5338a5f021629840ad8039004a19b40488a6d02ca20fc02f81c709ca18643d6416591de1eda085c025021629a453586c314dd04ae290850f05e1042e5308a5f025629b41a5802514d6039c08581c103860594024850511d6095449f86c314dd0596535802511de1eda095ca6b14de2ba2085c02514d6270c3cd8a6711de29bc46687671472080c35988ff065d024601289c311de039c3368a5f00a621943cd817502ca0dc4530857300720e3406487cf1192235408582f5102208041f883b102ba0124368856b012215a4095805b170504ae25582c88217144c22d83eb0d521a9435f88168187102c45f868e809b29740858ada804b039c33681d10c3229c40d18a6b083e29840958a690f22266c0618a6d01ce19b452f805304020fc4315862f0d76227c0af88e31662071c0e2804d164a29bc3c182fb0f6609ac1a6802483a3299c0df86190c561ba20d1c1a3025629a43c8862f09ce0d6c3938a6e826f04dc39041a3825629a447a8a6e8257030c6f48a6d01ce297c029817103a229ac6d68773112215f45388a6b12023abc1bf8dad14be00e43368bf90ace2984605861d1466056c3ae8ccb1c5229bc6fe871311d6229c20584271a1a299c2e6868f0ee221545a380c11dba27243728df11c160a2470381d3113a0f041b3840308ce09840958e1d067e13d426d81a283a329c407381d114ce070c0e0890906ee0b220e8ca6114be29c407381d100920ff41bb8681052a1c4c35d41d18f3629bc46687271146206c3178810818705940738a5f03a229c43a88a6b1202030c47e88fb14de25541b987090c5e2cc20e8ca67038629c453081d10f3629bc40488cd11450746535815b03f505965348791133609140e888b5041607f4535816509e2134424b85d100ca099417441fd94d21e444cd824503a21d3c45a87c70f9a1f240fe88fd07a907f653486190db107ee47285fd11d5030e52f875114d629840ad80e70cda29c453788551dba1dc45fc85670c3a302c3ae840b117e1a3c4808eaf02e238a43c782cf018607f40fd879f0bd90b3e538875114c229bc53589010f1e38a4073866d10aa3b743b7877117f2159c52f861d18161d7420588bf0d1e3abc0b880530a4629ac3b98dad11222fe42b3840b117e1a3c6cb87950ff629c46fe8a5f1466240475780390f4a0a4c564828f16da068c4758713114e31fc2578ce11996343446e82cf1bce077c73c45238a82030c2f6899d11ed056e0ad8028818729bc3b78dfd14d61dcc6d688911b2e1e543fd889714be28cc5388bf90b4a237434b8de71c160dfc2918ccb11d61c4c6f985cd018505d637d899902e9242630c885c9067298c37c858d133a01f2073c83314be2984073862b0c3210ca3a8ca6f15d103be3a880ee9067298c37c858d133a01f23cfc99d0f3d134e49e8a6a896f012441f41df94d200e41a582610e762b245aa40a194d229ac58484b7014238a473c84d3106612e40ef490186ee177a0ebc1d713a923de30c862f13191b0e47789c311ea1b62359ca670cbe149c36186b28b9b338453385cd15c631fa28fc5b70a3d1e3e3c889550c5e1e3a3cfc6f90ba21e7a456ca7f116622b247ac8cd03ae17942db878091bf0e0c47c845091bb367c448857d0f2a1b9444b8e0b13f9222e47c837488ef0f3c23b42c394c617444ce858d04f60b0a1eac3d51715147e28f82da910f2f1c300486b83aa37c2433cc990eb91e4e4d484ea8b6b23bc2da879282bf05640af84328b6b075c2da4807837e1f8446f47fd86de01fa23ecce3100d08fe538876713861ff411f847c8c2719ac044407d94c6184c03e44b194ea12c2165c2cb144d1b861b186e090b71f8437546959996109a258cce319d61a542584855941a185a039c26108ce01ca03cca6d069601e4194482d81821b9219ece13067a385232ecb210cba180221dcce30876299a33ccd9f0cf1201e53a8806905729d45e347c1867206423b6c8eb00d1077e0b181de8cf319e43b6443b9996256c21d46959996297221dc6010cba2c8214fcde9053d0ca6536826108ce0ca204bc1bf012d08de536823708750fae5328a1f07d627ec3e08694887b10f45344763884210443b14823970e2d0c0fa838e90332ac42138ae319991b960568a770dc9203e3bf8a750efe34345328ae319c6201e67586008feb19a4169446f88de11ac53e47f38192))) (q (ReplayFast.packedGroup 6 0x9ac22b81370019028635d8a66802b005c535878714de2334027872708ea0314539801514e20ddc209807d0a5e10cc094862b0c5a151a00ac01714de29ac3c3847514e623343c08727018a299c0c5865f0e222f2424880150e0a1e6422a407d8922201a033ca6f14da20245cb405b8dbe13fa027c01714c61be42c6868b0f2217442ec86150c2214443348902809316dc46082da808728a44a44017802e010c02d8a6d02ea287c534804f00721c2c53585dd14ce29bc530823100a2056c02488ef024e12744e2873f0dba1ee42aa87550cd210b42898199010e15c45c1859301921374125834d11621f740c683970c6e19c2024c70b14d601445338231009e1774537809114e211cc0ac84330c4218b459887a10f462c9c58b837306360122032c05114ce08c4538804914ce05040794049865a012202dca690696013c01c870b14d617745338a6f01222984118805102b60dbc21c804911de049c24e86ad0e7e1b744ce87dd0eaa09543348197033207ec497885b079901265338a7100920504239841f02ae070423b404f8bba298c4ce84410c2a18444c68b3111f61e8c462404994e223942fe82cc808729a4537865f008600e438885dd11c601245d689550ade0664280404994c2005c2ee8b31139626ec31380490e1629ac0218a69009e29b40ba8a6f1012197c2ee871111c61aec1d885650ac226b451486c5073d013e2ee8b31138a1c2c535865f0e22238c537809106962ee4080810306fe056c028841f00721aec0cc815f0d42086427084e511261234472813d077627a40ce81a508dd012653881d914d2010c32f8a6f00920dcc4aa856f033229b429b8abb14c101265388017138a2cc2021c65f14c61be4357401794de02445348a610092019c538841306ee01940ae801700a2010c0338a7100ca29a400b890109222984028829102ba0ff401c841314de197c571871115f217ec5d685dd0b861bc447185b70f5a02ec03e8adf073a064c3ba80e28087299c0a0847304620c242fe88eb08ed005e0338a7100ca29a41bb8a610092104c5378a6b002e016c0328a6b14de1e6c39380a107ce260438485e50bce12cc40d804f01d9005e533814108e603ac0218017024229b4574404394ce08c4239814102ba104c3a088eb0106021423b811f008503b60c6893e818b176c30c861b0189028632f805b092229a40328a6b0f3605741fe803914c20f9c03e87110de101f653788cd03f629b440488a280b7019c5388a6b14de0ddc466841300b603b40328a6900ce29c4537865f14c201241bb83fd0d020a540d08a6b0f361c9c050807c81db299c29781290e0901f653588cd0b862be42ab870480cb298c0328a670e222d62032ca630df2019c538837714d229840248413028201f403285fd0b8a29b41b78173059a1a1c0c786450b2101f60338a7108260ddc2978a6f14d623340948a630b1a1be44ce8a6b00fa1c12033ca6914de184c539822100ce29840f88901092203b4537861314e6019c1108a6903e22404248848509160574530805108320504343813b0bba067c5368a1f00ca03c42c986d11792088c1188473028205745a78ae9025e11da076ca6701da29a40ae83fd00720a440fd81ca81db29b44aa80ef0e2210ca033ca6904420a4420c8a6f03e2057401c83fd14c2014407c8a6703b2082c11180bb03f629b44aa81c906e603b447087b3069a1ce403380ef0d4206aa105c0f914ce072a0fdc6f9044629a41a584d700f624ba0d0c4910d8103e61108a6100a229bc3098a7314d207c41fe803902ba08c4115848b090a04ec5368a1f00ca03e44c180ef0cd210b404381aa81f303e411180bb15be1b442c980f081f329bc3098a73044207c4530822b0916121409d8a6d0fb223bc4e2849d02ea29bc3c284330cd21c3438c862106e615ec0b7838c81e329bc40487d904620144534804907fa00e40ae829108322ba421980ed11c213ec07c808301e216e445184dd12ea082c39b413b84620144534804900720a4420c834b0b820abc21e812104aa0b8416f813b03f612f40d0807b067607ca115ca6f14c2184c53981f114d2088425b836f14da027c18d8279019212741b9838c83e3298c37c858d133a17443e2849d138a18440f886691271088624e8a69047629b41a5822114c60ff401c8a6f14d62984024822b048a1e6c53542458e4e09145378a6b119a20da122c5b705b60f9c373422b94de29ac3b388cd0c2629cc050822b13861f5a11dca6b14de2ba2115c55d0a3908864328a6a841706344738acc82b3299c0df8a71028208ac20f815900a200c4281832d08ed08261f98469069e086a101cd9f0e7907f61fd822083f710640ae87fd02761a1a090c36f0696141441a82cc823f0b341c38121023d04d609a84da83f323ec2e941d78c82196453f41d3870204ca0e8c5dd139a2cc20e6c58b10ae24a2060cdab14d6030406140c78f62031a0e5c5dd09ed071e6d08db506ad07163df8428834f1bdc54641a386360dca011ccf9047633da010c02300420e3a0aac15502f6180a0b2c1cb039a180a085c01900360e3a073ca7114e6132c1be847b01d5030e05687bf0cf1005600a8a6703ce29ba050c01514de0246539866b0901017e52e8c7f0d69005600a8a63133a1be42c6807c80b720cc00ac0e7002a06fc336862b0c321ba2012c8bb048d) (q (ReplayFast.packedGroup 6 0x3061a8826480fb332c671895b1b56299c53281e513e601f2011cb95004501f64fc82eb05de05942f9807d13f20cb45a3402381820e3c0114197832e082610485fe88d311a42ff44eb88c2057a25ac9a7096913a6415860086a30d4475144d59bfa134220fc9a705ba1dbc20f44d186c60b74703854e899f26ac267424b919e092a14ec33910c60a7458444cf8d9208ea266ca6b119a20da25ec163034212f2265c8cb1356132a129c79d04a5132e3ce84bd8326094e21d823f82be109211ac36704a5067611f823480231b840ce826b124e37a4465876f002112de00184fe88fb10542c386791c26385419f87c108f912c64d58e070d9212c225ac9ab13e61b244fc8e070963218c11d44ab874e21aa20cc391162a1062254c75f062507ae75181eb0355129e32788950c9501f66d5807c881700840b2871c81db159c076840b1562338c25383790962135443e44a19bfa381a24cc9ab06721e744f38ea304f110a643d88770b76295a13cc8d304f21262135c6e113f211dc16e826a883f37a44fc42b58dc20d8c16e89ab0f3a10ec20c8e07124e232c20f82b508523a8c08d89e6893310a420f8424892f10e413c841f056a10a4751833b0355007e4f3801e89133a8c23044779bfa1062135c927135609aa237c9ab067208ee5d188d3032610940af843b047609e2008c9a7032626ac008842484d71e740b1820388ae10ec101401f9d4609aa008c79d0876057a007c01f001e0042104c56704120ba2234c7030dda219a1a8c3511d021b8a0b9cea902e509e6754827888c33aa438344579d4e05ca22acea70b3d10ee753827888733a04748442d9cfe20f2214ceaf0ef9064e7578192883f3abc425419d8ff6067220cc6cf033910562be819c88271fec44b43fb8ff622621c8c6cf113103be07784ec83ab07546f9436386c637ca141c3fb05050d5e32f835683630cf40d841898312298a1a3c8db07210ac61a38a7284430ac45a2416d892205b200cc019044108c61bb823083771d1c298414d83762dca09ec14d02790fee07686fe83cf2e5428c81e687f328145128a0287e7272c25a43eb8b6e0f56466879711450f2e0b486b8878304841d743bf94da287c4f2416d86ee05b212dcca3194a051c32d41d99bfa07620e2cdab0de6208c0e2422f84b608ba1cfc0f10cf236b43488d96873b05dc09d43918c8e1fa2026cce314ce2a8c176804d168d03b607682e882db0a440b6438f96862c820c4c3f7072e06221b2c3f706ca291a17ac8f9108908a6533871114e223bc2ee822884770bd411d41078952278c0f040e5981629842d881068187159c2bb840b01de13b45ca8679015a030c072437981de33aa08dc86302360ce2114ca71138a08a21adcb4709aa1bca141c8870efe135463f8282840f1184235820686af28e42d387110d790d3e230846d04fd0d1e472825286770bd473c40e791de039a19cc8310d450b762c1819e85ab29ac137828f05a902ce0598a6a82f336545348dad14d6384c70a833f0672223c0bc42b194d20fd4148825d05ba0ac219bc19516110cce38087ca865f17744ca89bb0ef105e60c8859b02f10cb60108bc485e71e240e840c38042059445540239b5629ac5ca8795018602b4590802305e501f603e8df0820f041c0ca41a59d020692184c9cd11f21e6c4ce8550838b36ac53581c509410be60b188d30bd63a3217ac3b7121d0bc6085834485d3159c29d42b394e628c415942cf94d200e43d442c98bfe2ac2159c80d09950a767098e15067e0ce444481910539071e5308c0b146603ca03ec1c700f90a7e539881d120a16fa14ec0030795086e231821a851b16344ce87a68513267434c428381e62c82104c2090aed09e6757884884d7057c132cea70e0d098640e87530d61091e47d8860848b12bc1a289c684830b7c1a382b2847739e44f3423187060ba210ec645043908be146822b86660cdc53e4221803e1c5a105c4eb12920ed4363420994a62282101c15f084907f62b7837281db0e4452980ec83f71c6c37841f191a6058c0f5c3b71d15068673f81a083cf36ac53588910f7e198a0ecc67f1c3e133a0e4ce1d099906ae41c8ea4834f262c46841a593163a5a0b1c16311a106860b18e96833f3834711419d9c16226a005c00b10dd065e005886c83273b7446c41739dba213a0afcedd1341057645182831149056e29b8498802300441df41598cbe069a039c07314d9055e3328854828310ec5324097812e299a09ec149082904ee1b28742826f12241044127890a07f2020c29d008104860f58a66823f0de453840f98c16299a079c0ef0b9d03c641680c081df15dc2d640ed85f22e3a073c9c50bba2632071c2550fb903162be889880b7000c02d40a1863e01a203eca691b2a080a033c74d12d224a2027c97d12820904189401787f229aa00aca6f002e00940278015108a1e4404888830bba0e0c5388b310c5a189c4dd89cb0f66057c21988b511660d3410b87e114da01940a0847314c2115c45e406594ce197c3c94051974e2e0a00ac0171106013c00a806714c20da4028807d00ca1aea028c06714c208c400a8051002e013c5388141082629bc539866b141a2074073872101060f445c14067802a2984028804f06d229c45378a6703ce0ddc388865f002e23a405087e1045e1e440d080670f660a6c17d8b25069a) (ReplayFast.packedGroup 6 0x3de538847306ce02a42ba801902d6136c2108539059a14cc55340df94da1dbc71484cf10c637f4703404996862a8c27d8048819f338c5338c9114c631f419680b90cb901b64f9806c818329b428b87d3069a0efa02fce29112203c420a89a700bd01b64fc8e29018a0a9c02f401d8f221b6c3f9801c80cb03fc024405f924e132a024c03505c60c2a021c1ed168607d457a8220808303040af402d8a260d1a005c00b14da00b44048a6e803b17244d1857f12da00744c4402d94d229b45cb400b94de002c40e82d9001616840168a6f14d2002c53082f50fb2055c533402d94e229a40058a63005a11cc021836700be29bc0058a6914c200b40218a7108e60dbc11681bf14c61f8424885ef01ae05dc1098215009204dc2488a7106ce29842ba845d08f217dc1768041014a0d441aa83af02d501260248a6a80bf14fc3c88a6b0b0a117421083d1089a0062024c3e50f221c9c06f404394e200b423981bf001629a453183890df21714537881d05ea16344d786d506ee1f1402180490712207451289ef0c7e15e403640498f02233431f8a6b14c6171437c858d0a6a26bc506834314e2298422e80b107a21134176800504da09f413986d3162616a2021c6f90cd61aba016c00b14ce19ac53186f90d5d007621080198e66045a005c00b110629a2005ca73001606fc3f08a6914e213d43c880190d6208d417d82fd03fe2984021814d037a2c94016843f0039010e5348a6f001629c427a8a73037e00641308a61046a07fc1b385dd08e61f84531853f134629ac3bc857508ba108408b80ff019e00ec36a401d94e20d9c2ee84730e162cc42cb8a6a803300540058a7109ea17745348a6f0f220cbc5398473037e1f846ca8025108a2cc446f89cb091a121c0ff87b311662dfc665801919222fe40cb820905d2109c43a832f004a1e442ee8b31139607e442288fd0f6622cc5bf88b51bd21c2c6d6899b1cf23a34714865f0e220ec449c81d714fe1d5c63f8a29142a071c43e87950cc637f42c389271196064c212815f08761e744d589a7015a370c00e87ab039900766e1815502ca180c3d786bd0a3e188c2f040199bfa32445fc820905d2109c671895b10fa065c43a87910bba1ecc45a8de91662272c3858dad004a0cbc714801902f625e44ec801d12b2019402f401d8cc61e5473c8e8d13e60074178826a803338a41978bf9004a1e442ee8b310e1636b40fc87b3116622d46f48ce3008632440cb820905d2109c43a895b10fa198c4cd8019069a272c535839b01ee2c9c134878b009225642058c0a81ef324410482e9084e338c4ad887d032e21d42ee89390dea31fc37b86b503ae29fc3ab8361003a25645308a5d01622c946518ca5028e096c00681b902060d5411582e680cb32443bf81af14b9012673c8587124e1e544f9810a8087324410482e9084e256c43e819710ea272c386860f035e075c3ab8ca50fa200764f98e791d1a1e5433185870022249c0aa810a8033298c09e84410df22c9c30786f4801729a4537800b0f22299c51c865f0d96092c2ee8049002a29bc533800b03161c442ee89bf06ae163c2938595138a29a400e80430f2228e432f86cb0d7e169c125801916fa1ecc3ff86fb116616ca024c32f0862267c36b87b28087299c53184ba803b299c51c865f0d96169c12586770e22062c0918025093a176c2de86cd09ee1ecc13486890d0a22cc1ab80650e962694566400b94e20ef402180191bfa365400a8c9114ce1dc4670800b14de2fe410482e90ca621d45308c0b035e28cc278887d0cc600744ac8ccb037500766ca85f514d20cbc5388a7306ce299c1f985dd1d1a1c4432f818b1b2a38a4012870b14d636b40d8801d13e60ec46f486e113f2107c3ab8415096100765338155041500665398467042e29a4537879114ce1c4432f818b0fc20fdc0b389390f6600741a6804914c20064054816707ee29cc248836708ce0d941b4829b02121c4c26f81d3024a003412f839880931e445338a6b0fd623344e68829132e03dc4a4404394de299c00a83f30bba0ef41d88a69004a1e443d988b303ae0d3432f8711127231fc27b85c31cf23654648877119c2002c5fc820905d2194c43a818b0fc229846058a3300320de443e866300861d244ac8a3314d21e443d988b51bd22fe47468d951c5232442fa8679066211dc49388cb1bfa085c3f08a69164a28cc3c887b3116a37a42ee8bf91d1a1c446ca8e29192213b439389cd07aa012410687b3116a37a471485b7199609a43c589a713561e7422b842502be09941228e07095627e42638528841b139c2608607041a18d2276ca331b5a3a346ca84ed1b2a12ac665852889db0b7470389ab0f3a115c212815f04ca3a8c12289e702aa046c5c38ccb0a510cc61d38ccb0a51010e5338a5b0086193a105c1650662180c4b7820a877b299c388865f14c6240a101c2e919222b6c27641b194d220245cb410b9d1a39e433c89a7036226ac085879d095e0be410141b1882a3a34538841f002227e426783bd1c0e06c443145019922102c1ad44ff827e0b3227aca7306ee1cd2278cc0b0e0632440d784ed86f2290c405440b8a6218e21c7c8b50a2621421b1c9f9081612aa1a8c46709be1ef2196c7031922298c63e877f0172202a0cfc2a70fde067a177c26f00fd07ae0af81eb08c10bae1b180031501)))) (q (q (ReplayFast.packedGroup 6 0x2c002834b09ea299c32f87110b86240c531821700720ff40b38b2501fa026c21a872914de2d9c393872d018e181a00bca61001600141a58a7314e2005c2ee89c5006a0dbc22e8053051223bc441869d1002298c39f8731085e085c053848f0579014e00b8a61006a0014539836f037e29c42ee800b092200743ec838714c629bc47986f90b1a14ac47787df133a18f40d4881f025627aa025c7110bba0d2c34e80e300a900d600a8a670e2229c42ee89bf0b4e29bc0c58a3906ae2d243ac87f8803b012c292401794e2127400a8a7114d62744530800514e6002c3cd8a6f099a23343b380170e4e16dc02987550b5e0b6c2928491003a067415d836f070e23ca00eca6b119a29c44e88a67031619dc2c785a70e2a1e5c1608527169212a2002c097021229cc09b84730bba06fc0058a61045a00145318035084227345358031003a0c9c33385c3162e050c28188e5059a09bc1d0401d94da002c5398109026e025c0028035084200544e6806d02ea287c73c8dad02e229ac3b9889114c62984018845d139626ec01c821718fe29bc404876f01b632446058469045a028c5198e8d0bba379c00e8bf901de048c472889f010a03d407f8b93071a05744528657069a1f74665818d01e616ac43e8879094e37f4140805e824729b45378809002a042404b8e8d1816298451980db000a298c63f800b14e604dc01a8421139a01b473c8dad02e229ac3b9889108ba00740ba8a1f139626ec01c8217014611cc2ee81bf172e05744528565069a11343e987d5024604e405883a9076226a452c85bb036629fa091c101020629ac018803914e611cc26d84fb016609b4075828f09e604fc08882cd0f960164202840f091a0ee2036ca6314c229ac018845d045a028c239836716ba0ecc00c857509f60b8c02280f505aa131201ac00b000a298c01c821718fe29b4537880901b60424530822d014628cc60580971d1a29cc09b8473002a17740df8171006a002c0028a630072036c0848a61045a028c04b8a7316ba100c03680db0bba2172036ca6b08ba15d401884db00da1e943c8872f0d6e095c27d89d7059901b62ee8b30806b39e450f870b166229ac6d687a50f221e8c3d0877308ba00c45938891003a0c9c2e188fd162e0cd40a1850311ca0b3405884db0e5e0aac0c68251069a21ca00ec7a10f462c9c3c88d970e1636b4536876f1bce32441b98bf912aa0b4c0768a5b147a078433c806c800b036c0848a61045a04dc2ee8a73037e00140a5814f02a600d41c182310b961edc14387a5028629ac4ce801d0a0618244728a49088100d600285810cce1be406d8a610146025c0848a73026e11cc2ee81bf14da002c50f870b0b8623f458b899d003a29ac05881430c1210742a180eb068213f4349401d91fa1552002ca73026e1774536800506ce04ec11840058df229b4537880901b6298404b810914e604dc23985dd037e002c0028a6d14de202406d810914c208b4051809714e604dc239800b024610844e68a6b08ba15d41d98019003a136c27d8035014a03d4043808508b60dcc3ba81251025048e0058a6d021204dc04b8a6f14e6048c37c80db14c208b405184730bba06fc57481cb14d602c422e84db16621e8c3d08373164e116c49c808703c603d407f8103020213ec00c877704da09740a24005943e1c2c4ce858d14d6091c22e81cb0162136c09d8b31114a1594210844d01660bb41478293000a09b407582d709e604fc0298b13059a24a418d808510762134150895f09862aac33d413b933a287c2c682470df21e8c1b98b2708b6089434941258a720b1c42040db94de29840848a730fb2298c37c81bf026e11cc1bb8a6d012e1774005899d088219145748a6b03960a44208845d00ca02c40594097893a0424530822d14da177406d8a6f15d229ac22e87e1138a29cc09b8473037e002c598880106e6116c4aa808701ea025c0ee80ff0165036e5378a73021206fc09b847306ee29b424884f914c21f6453186f9028e29b4084813714e60ddc0df8491167229843ec8a63172e08b45378473001604940a6813b08ba2ba406d8139076a140c33a83ac829b29bc5368a6b15d1051e477849d0fbe0b0c3fa40db85220fd434f80db044104de0a38a6d14de20240058a71026e05345358a63007227142ee817b143e05d4477849d10022cc43dc85e3066a0dcc1a3822508b505ee5368a71026e002c0a68a6b14de092c4048a63007227142ee8a1f02ea23bc24e880117762cc419a86dd164e0dcc37a845b044a1bdc214834682ab00e4201869f04ba0cca0a6cae914dd051e09b8a6314e604243ec8a60826f29c41448a61021229b45398b390df229c44e285dd0fb229bc50f863d133a23bc24e858d0ac625f4095828c824b00542e28711021229b459c89c50b8e18c44de805314de141c51c835714c2128c3ac822d019210da084ca670cbe1c440848a631205048e1a98401090e086a085c457091208fa084ca61021217740058039042e299c53680a3143e05d43858a6b14de255440483f3175a1fc44dd83b10f6605743918561069a26a42d58a29031a1fdc3ee89170ca104265368a73001604240b68a6b15d229ba084c01514ce197c5388229147229ba050c3030141029e477834b0dfa038c215405594c61bf401c8217138a23bc2cc897b10020cd40298055014d) (q (ReplayFast.packedGroup 6 0x11cc1bb802f0916121401e8a6d003a008c01780050b8a1be4571858d0052298201eca6300720ff42e0843d05be0b84530836f06d201fc475837b04fe02840bf830d03e500a65398485091629c41bb847314d2114c14883d907d22674014841d11d6044c00580b11506048426d402f94e229cc1bb847314da0074534845305220d2c00285dd0602200c1b5869b081e0f2c3128465005e298c2c6899d055e1be405e84410de2191438d8a6100ca003c01e808f006a0eec06640238cd62074011800111f21d92011c66b14e220741be801d082229b4534845305222984011800507ad008e531806b06de120200ec01d0e1629aa00eca6f003a127453580230cd21e5c46684cd0b6e228a018c1f3043e10d2011ca6f14da0074011849d14e629ac4668a61099a16dc1b7803114d6219400e403194c600c42e087a5114500c65348a6307fa00e4002849d14c229ac1a5818d04aa012c0b487270f0a1e941118030809729ac266890d0965008e335801d011229ba00ec01d0e1629aa00ec01d14e629c45348a6d0696008c358832900f219b40e085050e762b842b68a630076163405e89230a99008e5378a6914e200745398a6d000a0054530836f00a629ac7148dab1b2e34346488ccb093e302c3818427172a1e540f3879b139a39e41bb84731d1a0d2c6f487270096298c63f803907fa049c05c82a902261dac12a840d07c205a413a88ab105613a401189f308ee249c02a866d0cbe043c03482070142338c03e830d05ba384c4d5879d05f237a46cb8005002a324424f8703084e29a468680b91056008c53682dd13561e745198dab17f22aec0e2821f0672241c4f3867f02e61d8421281ab09d501560028a6914c600e41a58a610bba1bac0cc803189ae02ec56f803080a70f9c1b58504809729ac3cd89cd14e2144418c81850c921a6c09483e707be0e8447684fe806301ec133401d94d629bc466881d0f36228a00bca3f09562e244fc400b869e29ca002c00b0b420012005ca6f002e002c00e8a610062001402587e114e219ac5b5815714ce08b40df806d00a6112c4728075010a02fc07a405380da0d34005834b000a02340ab8a67003a17740258815141e19ac5108017042e014c47c845d16d606fc5388b1905ea1c2c53087e1016201543358a0f11f21c2c40a86f907860f742c6827b08421e9409d823701661294096405580de1e943d187a100aa029426e405591f229c417680b304da126c02a406f800a002c585806d800a012c3358b6b02ae299c0df8a61045a20545078a21145623e41fc8a711632002c00b82170072007402985dd0f720bd40ba870b00621f84086806d11ca0c6c04284ef12be0d641b9851b0ac101b603780e90bba29c405884db05da025c3d2855f00d9025e538826d0ec619441d581110fb9023602580050016025c046837512aa244c1b98b0a811b012c04b8005102a002c5388bb7002e00745308a0f0cd6299c0db845d0e66023204bc0050096026c00e87e1002e085c0058039009604345388005102a2edc5308a0f0cd606dc399845d012d026e4458a66812f136c53880e90faa045c05482ed158e09743878b55062a21fa046c815069a0f8c26d8af302aa1374380864c80a729c4335816d16d5012e5378017001600745308031000a29c43358a0d11f22c6453687e10072085c048815701f60dfc10c889314ce13944218bb50dfa063c0468381091a0eec4f4401d800a29ac3cd847514dd005e00b800502ae29ba00bca630b8a001400b801d00a600745338097000a29c4053800b08ba11cc53083670095014e1e183dd133a04ec22086090925012e53185c511f226742a184410096006200eca7114c6025c5338005014e026c530888108ba11cc0df822d01461be42e2866b00160df41488411003a04bc05880b309f6136c022806501ea0b54322808502ee16445d84017800a298c2e280af012e29c41b38053001600145318a61014e29b41a5899d14ce117423985c511f2150c00b8018815f23e41214053800a298c05380970b8a29c4005805311f2090a053ca6314d6026e1848004812f001444082d880db03a403780b280bf29c423983670e661e3400c40558cde298c01c8a0d14e2015426d872f031a17c43ed8513054a2b9449686050d8d0156538813902320e94057818680a729b41bf8491073a0bf403c404b8c8a019201aca7113d209cc09c831c802f028c032821d01d100160058005069629cc53080a3002e00d41bf85dd00a61c2c0258a67037e08b41b7845d00aa29840028035002e012c5338a7306de014c00585dd06fe028c1a586f9051216344ce841d00be1234243820f03fe00a447282cd02d60eec3e9405f933a163437c8a7308e60dbc0df85dd0caa0ac426c88df04620c643e285550f422c9c307890280ab298c10b803900621bf447282cd026603e426d80e91086003406a80d910bd012e005800514c2005c01a801500a61c2c2ee8a7306fe028c1a5865f0e22170c02a8a63042e00e410c8a6f00622c945dc80fd01f61394271889311ca040402586fd03fa04cc59884db001a09b402f8421091a0eec11783a307fe2d7a02fc1010206028c539845108d613843bb80dd01c20b4202ac7110cbe240a029c00b000a005c01a8a7309ea05b45338a630cbe1c44481403594d6177442e8a6b0f36273400b8a610146) (ReplayFast.packedGroup 6 0x115c212815f091210e43b08ae9047901d60058de71b2e001453481711a1a00546058703192211a45318819172a198c00e876f00562b8c0678679018a1dcc5308073009627e41538e2913561b2437c85dd1d1a39e43b4899d08821e7410284a10c8a234c431806513ce12bc0854073800a298c1eb406f843e2a0a034cd0d08d220645ca8679101e2fe456d404b89920e9a010c9f906c60084025405398fe001400a8c9117f21ad45198d0d19960a0a025c165174100ae537801d14d62ba2013c8b908fd008e39c8537068d002600285dd11f227343cd8991132619ac5808175102a00241fc856080170074534834b0056002c2ee8a6100462714025869d11de2cc43ee86dd0f42009a025c00b00460a24531402786462c9c0cc8aba804729a400280150016009c334866706e6008c538866d0d6200c46868c0b0e06324432f82c9172a365c0e88dad0f2a177459889cb137605c4331801d02ea39e4671802b14de2024746877319962fe4219895b035e1c340f28dfd1c5215844f98659002100c62ee8b3114c62674220860f0865009e00e802b000a00540058a6114e229bc0118a7314d20dfc7468c91181611a451985dd0ee60d2c0b88d971a1a2fe40d78027000a0152013ca6318fe077c01c80ef1cf2332c5ca885d0506198c6d685f513e61b8420c802709ae01ec19283230fba37f420f84b900621e94149889f0ed900c600280150bba21745308a33181629a43b9834b192234341578aa503222e4c0ca88cb1612064c2688252804f0014686801514c228cc60585dd17f2324423480ef172a365c0d78a6919960a0c2fa877303be21746d689f30dc239e4378871119c6140458481d505ba12e46fe84d11c0e08ec714811a80470074011855314dd008e00e881505b20014335800b003a283c53881b70056298453785dd16022054534834b06fe0034531803911f205d451081f70f720fe4515854b0e46142428580230446135c03d83230fba261c3d280270b3a0b9426d835d016204141c0809480470014591400d800a0f5a005ca61005629a41488023007210f417082df003a1704191831106420954006834b06d21684539836f024e23ac4fa800b09160b3c56581f3044e087c0254023800a298c014800d94d200ac148801d14e2008c53983770062170419080690cda0034530403194c200740158a7114de20240028a630df21714571802314e60ddc2398a6908a60a441a5878508662d3c33386690e3601a405883d5064204bc55282ed01060f3407c808e804700c453080228063001453183d6805700745358ae914dd003600e8a7114e60ddc5348005001a0a5414b88eb00d20c9426b8784801b29cc00e8a7106de00c4245837708e6049c534803906961704142843d04aa0c84188832302d209fc0e088eb011e00ac3ea86ef001a087c08183bb02720ea408e840903de120a018ca7306ee29a4401836b064214142e04023800a2c8c00e8a6909ae0c8c2e0829914dd0076002801500461774534801d0ee629b41a58de902e2365c6488d0d14c2302c51987030062014c0ef80391cf21c2c6d6889100de271401485eb01ce23bc3988b31100231fc3ee86dd0cc21e841578ce305922c9c5fc8aa3172a1e140838ccb0f2a0e7c26b89f300f60c3c4fc84770322384c16e84bf097207641e984bc80df007401180530e1600c4746806f006229a400e8a6d000a00540118a6114de3a340b8877300a61c2c6d688911922302c2348703146637a46cb8d0d15c620646718b950f2a02b46658bf9035e0a0c4f98dfd13f211dc703841f1c5201b2037cc7f00b7001400a8c91181629a40b887731b5a224453681df1cf211a45308a331bd2365c6868bf901de332c5ca87951c52016a036c29d099d016e05c80ad1b5a365c14189f313f211dc13582dd124e0e1419b846e80ab1be45ab4053800a298c014803114e629c4534801d14da0dfc0028015004629845378e8d1b2e05c46868c0b0e0632442348a6310322e543318ae3019e17d46f486790df20dbc2ee834b0e1626742c68dad088225f44f9864508ee019425780531cf201cc07b40539bd229a43b989f905ba298c37c863d0bba16344ce897d0f1612e44658193084a057c21d879d07a637f470340318062184c5374031800a0054011801d14da00c40ef83d718fe37a46868c91181611a43818a6114d2332c2138b951b2e28cc5fc81af050619e42fa870b1b5a27cc0b88773112211dc73c89f905ba12e4335886911f2283401c834b14e23a3453782630902338c2808b0909aa1e740298449088602c401e82af0f4a025a029c8d31062001400a870b1b5a29845198c0b14d21dcc6cb8c911a1a38a408d8499092e3a7474f838512f20f141e3896900b500f64188dad19962fe46cb8e29023612644f38e9d1d3e0e144bc827912d21b7c25b81aa8063001453183d68047008c5374029893a00f2011ca6114d229b400e82910052298c2e08255007210f41a580230c2629cc093808b06de0da40b488eb001600c424582cf043e10d403d8aba806309545398a6306d223ac005836f070e05a417082df024e00e4148806b13ea105c478830d063e00c2025ca6907fa05fc09a81ac807b1f7c0a481510a9100be26484aa805300140118029093a19a43ef40298df21e12011ca6f003a29c45368a6908a60a441a5802314e6))) (q (q (ReplayFast.packedGroup 6 0x381a000c0050002299c35d40079a1a2fe40614001800e0004005801d0026009e53480050bba29bc219870d005a00e4013402d8512298a013c24b101227142ee869d143e12744778175166220042038429005a0dca009c005000e00042ee801d08661c34535879b0bba29bc40488cd09a622bc14588b71162178c16580b4800f29bc00280151922302c2348a61146600040058de7003a29a40b88d971a1a154c3b7829f004e0fd4038877305221a7c7148bf900ee0da400383e90916012423d8ab908e611b46fe8e8b15d2004c6d688910b0e010403c8000808331fc077807319962e5433c80430042269c19d8e07135623bc0d488630d9222ac5d181a70d76115c671804108490126000829f000e121424583e900e201dc534801d004e0fd414885530092000400280288093014413f845f14d200e41c98395095a0ab2021c0051a1a00546488d970016379c6058a61146636b40108a690ee605c423480ef172a198c03986790bea0fec00089a713561b2403d80751d162c24127867d032a023c16680810321004e53483f505221a7c0248aa3036a010a003ca6900ee00e400e880900020a7c0388291004e0db41fa824b0aa62714401845f08c60144569847100f2127447781750726004c35582ad04e222a4003816f0f69004e1b688090726004c35583ed0346229203dce0710c62e8c4698c0b00ea279c5848173032a039421289e302be0f242444079800a00a2028ca6900e200744048001053e298403b83690522009c1b683f511d6095c3f386ab0e5e0adc15c849d0bba2294100805106e501de00280010052298a03ace0710c606840f888250ec210b40b981eb084901c600e880914d61e6c46688a2804f0074000876f000a0054605870314c228cc2ee800b1bce29a40b88d971922343473c802914c631fc01380b90d761dcc1488ce30592012c7148b951b5a2fe43318795040602b41fd81e5124e27cc4fc8dfd00bf39e42f58e290ede0a9c4d58163000a00545fc86bb19c600a463f8a630aa629845198c0b1a1a381c43181a108ae10940af8489085a1d844128b0919961402029c15f0849012e002849d10120f5423f843308b6093438d8087058a0afa015cc0b19223434067804a804302e414189f30041009e5358371093a202426688cd004e0b6c289802b0f4a1c9a015ca6b0ece29a41fe8039143e274449f82ab068e0634306850711de1dea000c00b1bce365c0028a6902e2343400a8c910002302c234870300a61a545ca8663003a00ac5308a6f0ede017c5fc8a33199606bc1418679018a17743b98e8d10ba36b44f989f9054e037a02fc0050002017c333866906e600c202fc00500aa298a029ca69000200740058a71005629bc02f824f1012014c2018a0f0cd606dc5db873300e101ce0028015192206bc5308a3318163434665828280e320240028bb70bba19ac5808a0f14c205d447c8a210f720fe451587230ab214240c68745124a1f94328898d13aa14dc28987a506e60a8c193861f0d8e023c06586f080bf00740058de700560004002801514c229bc3b7880900a632445fc81af0bba19ac5808a0f18161c0c5198a690ee63a340b88d971a1a39e442e805502ea23e451081571b5a31fc3dc83f91456338c07688910f2a152c3918509040602b41fd86a70fca079428a89f30c9627e437982a7161212e441883d30f3a017c6fe882480bf07244f38279035638a43b04053800a0f5c531400194de29c4015841114d20a44530807306d20004539837708e6014c2fb824f0e66103c47584fb09160fa413f867d08be01fc047808500ee03d4176807900bd014e0028015003a29a40158a6100022fe471480731922302c2348a330ede1dcc746800b1bce05c46cb8d0d1cf2014c6fe8e8d14d200ac002801514c200047148e791922365c00e800b1bce1dcc5198c0b0e0601a40b88d0d08d220645ca86630ede2fe40d7880f0bea0fec4938a7115d236b44f989f9054e26ac3ce88d3025e2b8c671899d0b1a287c703886313ce05cc212815f0912118474e81ab00ce1d84001882516122d1c665853080a731fc02980ef172a198c33c80c5124e2ba46d689f313f237f401fc17510122fe47148c0b0bba1dbc68689a713561e744698e0710c6279c0b9842502be122423083850c8219640d58761104a2c243798ce307e617ec0ac8bad0ac1000653480730072001453085dd003a20240158a710cd6283c0db837d00ea17dc127873309f600fc53085f70e6613ec5348a71049e0da4208829100020f2c4758085013e27fc03b80f505da017c1198078807f0acc01f86e903322c2c38d80ab0e721f4c038813f011d01d6002801519222fe40d785dd0cd62c0400e880914e2283c0398c0b0e062984519876f14d200ac3b98e8d0016379c0b88d971a1a39e447c8a21001205d40ab83f9145636b40978ce3059222447148203172a07943ca867913e60fec4fc8927054e26ac3ce88d300ea00141eb407598fe01d4404864115121c9203ac0750de61284584886313ce12247518455084a04543b08dfd104901e61138065036a2bd203ac64f115622c43534073800a00546488c0b08d21c0c00e876f14d200ac3b98e8d14e2002c6f381711b2e34345318ae31032033c5ca86790cc603140398e29009613244fc82a713561b2403a83b71bfa232c70388631746) (ReplayFast.packedGroup 6 0x17742198dfd000200d40038005002a29840068a6d0ede000c2a9800f1c52365c6f3800918fe29a414880390ea62fe40398c0b14660ff43888ce300160e9c4358e0710c605c46868c9108d203bc5ca86630cf203140cf89ab0d92177424e85eb1776287c02581a7161220943b081a508ae10940af848908723a2c23980110f460dcc593831b08b6144c0cc8347005a216411c4013802600145308003138a00d42ee800114d20d2c477869d10022cc436e84950f420c0c59384d70f09004e0138a6c8023000c0008035000e29840068a6d02ea287c477870d0ea6154c007836d14d20ff41488039138a1774461875b114a011c4c9850b069a09341c983970bc60d8400881c103860fc4282802280231164242848b00de060a007c001006a001c002801514c20034536876f1bce29a41488c911816002463f80b90e0628cc00187730bba05c46cb8d0d1cf21aec67182c9172a198c714804b17f236b4101879503ca02b44f989f90722249c6fe805e801b0da417e82fb024e0e1c4758013082e00aa004c0050052000a003c005000600a4531400380060004539882705b1000e0018a67000a17745e4400394de001400a8c910002001c5fc81af14d205c401a877300061c2c6d68891001e302c234870314c228cc7148e8d0bba365c686876f001200346f381df060e39e46fe8abb19960124213828319c62e542fa89f30a62104c370841f0022133c74e8e9f10c625a42a282eb1c0d003600480070006003c7468dfd0ede001400a8c9117f206bc5348171006a1dcc3858dad1122302c234870314c228cc7148d971a1a161c0068e2900d2203c25a400d98fe03bc5ca8795015a269c26788631c0e332c0104009800e0014000875302ea000c2ee866b11f202dc1fc8b010f7228ac284850b1151001e01a80030e16003c746800718fe016c00280151922302c0038c7f017200045368dfd001e00d40ef8e7914e229845378de914d205c43b980030e1636b444884730e0628cc7148e8d1b2e343433584470896113c506861701622fe467180ed1996041c3ca847d0042140433c89f3124e0b74703829d161226ac5d182b5104200f2003ca6d1bfa001400a803514de37a453481710ee6000c3858dad1122324460584690e0638a47468d971a1a1dfc5718819001a338c5ca8795015a10545fc81af1996050452e89f306c6107c703806c800729a4007803914e2001400a8c91181611a45308a3300021d4c7148e8d006a1dcc2ee81711b2e34342088377005629b46f38bf90012000c63f80ef172a198c5378dfd0ede2ba400c85871b5a04bc73c833b0f2a01cc2ba800713e613ec4d389f91356381c364886311962e8c22b842502be122421c8761104a2c240058ce30cbe1c4457c85fb0f5a238c06084228033365c0028a6902e2343400a8001006a29840078a7108220ddc0158a6d17f228cc6488c0b08d2000c63f80ef172a198c0048de71c523a343b9876f15d236b43ca800707f6249c6fe803f19960082005cc7f000a0054686801c8007002400280151922000401a8a61001e29c42088377005629b45fc81af1bce29a41fe8291007211cc60584690e0628cc7148e8d0ee605c46cb8d0d15c62064034880f172a198c0018575076e17dc27d8a6f1bfa1dbc5748415134e36b44d589f30d9227e44658e0710c62e8c22b842502be122421c8761104a2c24005848507d2122c222867d006200ec06880d3006e090427983c10031002e00280150efe00d45348c911a1a1ae4665817d005d000e5378dfd1d1a38a473c8a69006a1dcc6cb800502e2343400a8c91181611a43818819172a198c0008a611466003c538841106ee00ac5368de700d22fe40d7880f0bea1dbc1fd892715d236b44f989f9033e002c3ce88d3025e2b8c671858d133a002450f8e0710c6279c0b9842502be12242308e9d0356019c3b08003104a2c245a38ccb0a6100ee03f808f00b21c7a018c005002a1dfc6058a61006a29a46488d0d0302332c017c065009900260008035000a29840078a7108220ddc0158a6d143e29a414884730bba19ac22380d7089e01ac0308a6f00ba01640048617025e02c427d80f500861c7a015c36914d20a4417e82fb024e01ac475848b0025003e53180050062001400a85dd14c6267437c858d12fa00d45308a690882191403284af1d1a1dcc6cb81711a1a324460584690e0620645ca86630c7a00bc2ea8ae3019e17d4000802b0dc20fec561803b143e01440078de713f2067c00586c9119613247148041161212846fe882510c61d845d1804e80630154333866906e600c2027c439009d003e534829106960bec18281e905520f640074051800a0f5a017c005002a1774531899d0df216344be803514c229a4220864500ca12bc561803b0c7a365c0b88d0d1922302c234870310322e543318ae3019e38a47468a6d1bd229bc33c8dfd0f1610544d389ab0d92232c006802f1c0e218c11d8ba30522115c0f4801f884a39e400f404f88ae122402940498cbe1eb2021c22303f501065748a6e806b29ac0008a6f0f3623343ad402d94d200e455f893f02d2062200ecccb0a01004e1b48a6907fa00e414882fd06960bec2e084df087a05a418182ff05be0b840f9813102fd003e5318a69052229c41bb8473133a0fbc20e866d11d60abc027800f00ce00d2005c3d31bfa)) (q (ReplayFast.packedGroup 5 0xa003c8b510121d3c50f87b30f0216f422d8859071d000e5378001003e00040018de910122e5a001ca7106ee000c2088005002a2c1c0008009001600341ec83e907ce2fe43888ce3181628cc1b48ccb0a621bb468687030bf232441648b9509e206bc0f2868d0f2237f40128e2908e63a34386871b000e111426f80b1027e19f41e780eb1cf20bb4022803310521d6c6d680c9151203c429e841500ae249c05d88cb0f0a19a40094007800a0054583800314e20004004800b001a122c1f38bf90e22338c6058a3306d2332c29881270dda343438185f919220b245ca84f1035e0794346899b0f2237f40128e291d1a1c64386800f1b5a03c420a80071cf20084493881f0f6622cc0eb88cb003209a4011800113361c643868b071c26385419f87c3067a1d5c00883450f1622344dd8a97003603fc019809310ae058400e4023934e26ac3ce8457084a057c24489e710c6381c00b8b4706b62dfc63f86f90b1a190c1084019903e206c58385b70c662c9c00c4021800a00543888c0b0dda343438185f919220b245ca8a3319c600040018bf909e206bc00581e50d1a37f40078dad01e210545838009001a0f9c6658531004a38a4746870d1cf2249c3c08a891196004c0a481510cd215240cc8c7f0a02005c16e8e0713561e7422b842502be12244f38863023638540bc885902b62aea00fca6d10122e5a00ec06304920d7a00ccb170c3e2642003c0070d61004e012870d1512231c0648dad13361e447468a7118161c446718719160e00444d389ab0f3a115c212815f0912279c4318e07002e2d1c1ad865718fe19cc37c858d0c86084431940119336384c70a8757111a22244478673137618cc1348313068a215c0b0804506be201429e400f94e20ddc0018005002a2c1c0008009001600341f38ccb0e22302c3768d0d0e0617e464882c9172a28cc6718bf909e206bc0f2868d13361e446fe80251c5211cc74687190e1a0bdc46689cd07b61c9c47e85a3108e1304273832b07aa22cc3dd87af18fe075c6ca87e30a0211f433c812910a60e9c255841f0a1a385470389ab027e218c36487fd1746069c12c8457003d00361b7836914e20ddc23983ef03821a0c47584df05de0e2c0cd811f1006026418f8317039e0c3404e83f103b60bb2005c99b160e298c09e84410c1e1b6447d854880131e4401287190e1a2c1c335881d11f20fe4339850b1159001e12c88ea800729ac4e680010f0e233458386d911fa1c9c42383eb09821ebc30340018002000c0048a6f000a00542ee8003138a001c53385fb0cbe2be42d787110ab50026539866b104e18ec537400794de000c01a8013000a) (ReplayFast.packedGroup 3 0xc0008a64800729bc0488a648003297c2ee80050002299c3888432800329bc004800100061e4413b88fd000d002653780011106001400080031bd2002c5fc800d001e38a47468005002a0004001841b192206bc605870314c228cc3c885dd065e34341798b31004a07e46d689cb0d7610cc67182c90e1a18a41018b950eae37f40f288d70b0e03c44d384cf10c6381c00b800918fe0d242a4400f8bba298c0fc813d164e0152006c00100061e440e88a6a8017000c17a80008013338c5198005002a34346658500800729842ee8003000a10ca001c0011106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008000000080080005400000000000000044000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008000000080080005400000000000000044000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008000000080080005400000000000000044000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 90, 154, 156, 158, 175, 187, 219, 229, 235, 250] 0x400082008000000080080005400000000000000044000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
