import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1aa33462885)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe2043f877) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1021fc3c877)) (.fork (leaf 0x1da2f45688d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ba3346588d)) (.fork (leaf 0x1de1fc37867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a22442883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762dc59833) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc958b240)) (leaf 0x3783f0600bd1742d04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 7 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1131c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17626c4581b) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021fc3e879) (leaf 0x105603404))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c236464899)) (.fork (leaf 0x1021e434839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x114a27)) (.fork (leaf 0x19a2b44888d) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc257d23c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1e43b857) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229451885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x18e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb7567236)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1021e420839)) (.fork (leaf 0x1d62b45582b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13e2644b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd0599244)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1d21e434829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4988b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd216428849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x78070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x19623c45883) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbf57723a)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d432835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb45612c0)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x15229c14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10c15f) (leaf 0xccd92242)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3a05406805)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x11d633270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc5d84306)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15224444885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba15429815) (leaf 0x11c808)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17a2b45582d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2644b887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a432849) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23d46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1ec3783f) (leaf 0x130830))) (.fork (.fork (leaf 0xb212423845) (leaf 0x19231444885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x43)) (.fork (leaf 0x16e2a453887) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623c4688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11a804)) (.fork (leaf 0x17a2d459835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xcb58f240)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x14621c42883) (leaf 0x106605408))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1e2304588a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10a20c02803)) (.fork (leaf 0x1d22c4548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222443885) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a2d2)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x19231c24847)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd1d9c336)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x19e32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17627c4d81b) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1f21e43a869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x7e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e2384688cf)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a454869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xb65652c8)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225442815) (leaf 0x124641274))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1d636c6584b)) (.fork (leaf 0x10a16d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1de39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda17426845) (leaf 0x119882)) (.fork (leaf 0x1762d459833) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22a444829) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xc7d8830e)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x42004)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13222442809) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1ca38c32863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1181f7)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd45a1246)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10a133) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13225444885)) (.fork (leaf 0x1da2f45682d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc3a859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b45686d)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114621440))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1fc3782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17a2d459895) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1a624c29813)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3c841) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f23846c899)) (.fork (leaf 0x1f22043c859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23bc768d1)) (.fork (leaf 0x19a2b446885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f2fc)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e238468891)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf21041c835) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14e25c47887) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xb8569236)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xa213424845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd159b244)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1151c5)) (.fork (leaf 0xf61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1762744d81b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19216424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23646b899)) (.fork (leaf 0x1f22043c875) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf3)) (.fork (leaf 0x16e29c51887) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xc057923a)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c629c51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x10c611420))) (.fork (.fork (leaf 0xa213424811) (leaf 0xb55632c4)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf21a41c829)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a885) (leaf 0x13a844))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10714b) (leaf 0x1c237c6e8db)) (.fork (leaf 0x16e2d459833) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x11e21c07807)) (.fork (leaf 0x1622a444829) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8630a)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444885) (leaf 0x13583a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbad6e238)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1b634c2d853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x123896)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1aa31442845)) (.fork (leaf 0xd219424829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1b23244c889)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43b869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe57523a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1e43a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a2944a885) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb3d60234)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x720d414825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2644a885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10815f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c42883) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1e22c454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x9211404805)) (.fork (leaf 0x1d22a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13e23c4380f) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15226444887) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6785f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19a32c2684b)) (.fork (leaf 0x17a2b45588d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13e2644b817) (leaf 0x128649276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x104e02262))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23646a899)) (.fork (leaf 0x1f21e43a859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23bc6786f)) (.fork (leaf 0x15a24446885) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1f43a835) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x12e23c44887) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151dd)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf21dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1141f5)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x122814)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1181cb)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x16a2cc51833) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ea354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x15a29442825) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19226448889) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fe2043f87b) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd4da2246)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ca33462885)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc74879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1e23b46686d)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbcd722e2)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1fc3784f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a29442883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x16e2cc51893) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x19e23c2780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240)) (leaf 0x1121bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3e841) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c236464859)) (.fork (leaf 0x1f22043c869) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1131a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15a27446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762ac5182b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13225c49887) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1131c5)) (.fork (leaf 0xde1b435863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce39471863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b4548a5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x73)) (.fork (leaf 0x15e29c51827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19626c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xbfd7823a)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23c474869)) (.fork (leaf 0x3105209411021441004) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d622c2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x820e418829)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13a2644a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1f43684d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x10f1fb)) (.fork (leaf 0x13a2544681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x14624c42883) (leaf 0x132834))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688cd)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x6a0940a805)) (.fork (leaf 0x15229444829) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6585308)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ca2a452885) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19224444885) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea15429845) (leaf 0x11c888)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c4f85f)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x105145) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45588d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c43817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x123816)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb214424847) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f22043c877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19623c4688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a25446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11a884)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a25449885) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xcbd90240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2744d895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea394718a5)) (.fork (leaf 0x10e21441803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822c454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5209404805)) (.fork (leaf 0x1622a453829) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x15a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc458123c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19222443885) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb956b2d4)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfa1d43685d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf21a42c849)) (.fork (leaf 0x1622b45588d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x127e48276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd259d244)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x19231c43847)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17626c4988b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1822f4588ad)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42c839) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e80c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11e22443883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0xb6d662ca)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf21d41c835)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1111f5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x10c16d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb0559232)) (.fork (leaf 0x16a2cc51893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xba1340e80d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc8589310)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4c018)) (.fork (leaf 0x1ca2b452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbbd70238)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1181df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ce38c33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd45a1340)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19a31442845)) (.fork (leaf 0xd219c24829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23d474879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15229444885)) (.fork (leaf 0x1da2b44682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc3a839) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x60040)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1da394668ad)) (.fork (leaf 0x117189) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13225449885) (leaf 0x139842))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xcad8e240)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x11719b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f43c841) (leaf 0x106605262))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23846c859)) (.fork (leaf 0x1f22043c839) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23bc748d1)) (.fork (leaf 0x15a2344280d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc3d8023c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1e238468851)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13222443885) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb85692d0)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xca12422805) (leaf 0xda19426845)) (.fork (leaf 0x1622b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c49817) (leaf 0x13b846))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1181c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d434839) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x7c078)) (.fork (leaf 0x16e29c51827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a23445885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10c159) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62cc558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a464869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb5d642c6)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1aa2644a885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xce595242)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10616d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0x108609264))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x119802)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd212414809)) (.fork (leaf 0x1d22c454829) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ba354698c5)) (.fork (leaf 0xee19c2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea15429815) (leaf 0xbb56f238)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1101df)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x112a23)) (.fork (leaf 0x16e2644b817) (leaf 0x12964b494))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd3da0246)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a424829) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f21e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453827) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbed7623a)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c629451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4561234)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3846e89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x720dc14827)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121892)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1b63346584b)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x14622c42883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11221404805)) (.fork (leaf 0x1d22a453829) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x340580a012223044010) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13224444885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba56d2d8)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2644b887) (leaf 0x128649490))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e244)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xf61ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1622b454891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a839) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x670ae13c24045086)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc1d7c23c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1e43b867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131e9)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b886)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x15a2ac4582b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1161f5)) (.fork (leaf 0x1aa2744a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x14a22442883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1762dc598a3) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x54028)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1922a44c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbc571238)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1021f43c875)) (.fork (leaf 0x17a2b45282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd4da2342)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c0e5c1cb1769031e11280c7818e2e8a112cb9b044b2e74035c06b044b16ac53e406b80d608962d38a788027087c009c01318f9087e637821f83b631c2009c013043f317c6364013842a004e0098c5a842b313410ac1d5189d004e00982158426085600b82159892085662582159866085661a8215842a087e5f3821f9806087e10c821f9856087660c821d9592306a10ccc091829085661a8215986608565ee8215958e2f7a00bc213002f005c5f642138426085610b8bd68427084c10ac1d3178d084e0e5821384262eda009c0c70025072e06381cb83962e92063c0c7042b07345c840c7818e08560108215841e08565bd821596fa08565b8821596e608565b18215969e08565a48215955e2d2a009c013042b072c10ac213042b005c10ac217042b074c10acc31042b302410acc15042b30bc10acc1b042b306410acba5042b2edc10acbc7042b2f5c10acbed042b300c10acbe7042b2fa410acbdd042b2f7c10acbd5042b2f1410acbb5042b2e8c10acb9b042b2e7410ac0dd042b18a453e4017802e085610b8bd8802f005c10ac1d31791005e1098017802e2ee2109c1cb042708745d441cb8396084e0e68b928397031c0e5c2191701031e01080c7842a2d92010cb5d0043072c5af4013802600866048c1680270084009c21d0027005c009c2170027074c009c1cd00270854009cc050027301c009cbf300272fd4009c0c700272e4c009cba900272ee4009cbc900272f64009cbeb00272fb4009cbdf00272f5c009cbc700272edc009cba500272e44009c01304272d94109cb7b04272dcc109c5fb14f5004e5ae801380262d7a063c219018f0854063cb7f018f2e04063cb73018f2d94063c0c716bd00861098021842e00860e98021802e008610e8021839a008610c8021842a0086107802197de00865f8802197ba00865ec8021979200865dc8021974e00865d48021973600865c9802196fe00865c0802196e200865b380218042087e5a48b4e843b073410ec21f172907365c481cd839a2e2a109c2170427084c5ed4217979a085e0018bce8427074c109c2131795074e5de81d383a62efa109c0170427084c5dd4017845a005e10f80179756005e5d680179736005e5ca80179712005e00b8b8a8427084c10bc22d175d084e10b821384262e6210bc21d042f085c5c3421d844a087610e8b6e844b08bc112c22516b508be7a8822f9e9e2d1a116c213045b087c5cb4213842e084e1098b84842f087410bc21716d90876112821d843a2d62112cf4f044b3d345a2421f8426087e10c8b828427085c109c21316d5085e10e8217842e2d5a10ecf4d043b3d2c5a142198426086610a8b688427085c109c21316a9085e7a582179e922d0210ac213042b083c5a942139e92084e7a38b3e841f3d1c107cf451679080e1018f0a84133c24101ca931e0d002e0058dd283ff002c6e841fb8016373a0fcc00b1b9907de0058dca83cf3724005ca891b8d0026004800b95fa002a0f2c00903cb2bec00540078012001e57c800a800b0014003caf5000d078e00281e395e6001a0f0c00503c32bc400341db8012076e565800a80070014001cac5000d000600080039586000a0ecc00103b32b0400141d58002075655f800283a700040e9cabd0005073600081cd9572000a0e5c00103972ad400141c9952a07265458aa6838f2a4c0e3ca891549071654581c5952a2a8a0e0ca8903832a4c55041bd92d6002a0ddc965001506de49b800a836b24cc00541b19262002a0d7c92b001506ae494800a83532494005419f9246002a0c2c921001505e60058179923a00220bbc00b02ef246c0044175801605d648c800882e7002c0b9c9170011052e005814b922a00220a0c00b0283244c0044137916e001a098c8b5000d04be45680068253222c00341279112001a091c887000d04864428006823f220c003411d90fe001a08dc87d000d046643d8006822f21d40034115800e0456438800482272154001411190a6000a087c71500050436389800282171c4400141098e1e000a083c65900150416329800a81ff193c00540fd8c9a002a07dc64b001503e62e0800681d716ec00340e98b72001a070c5b5000d036e2d9800681a716c400340cf8b26000a065c591000503262c58002818f157400140bf8846002205dc421001102e620e8008816f106c00440b588320022058c417001102be209800881530ffc00440a787fa0022052c3fb0011028e1fc8008813b0fd4004409987da002204ac3eb0011024e1f3800881230f84004408f8012023e1ee800a811b0024046c3d90015022e004808b87aa002a044c3a70009021e1d28004810b0e8c002408387420012040c39f000901fe1c6800480fb0e2c002407b8712001203cc387000901de1c2800480eb0e0c002407387020012038c37f000901b61be800480c70014031c363000d017e002805f86c2001a02ec34d0001016e0e4800080b3071c0004057838a000202ac11f0011014e08e800880a30464004404f822e0022026c113001101060888008807f043c004403d81fe000201dc0fd000100e60488004806f023c0024035811a0012019c089000900c60438004805701fc002402980f60002011c05d0001007602c80008033015c000401780a6000200ac03f0001004e01e8000802300ec000400f80720002006c0330001) (ReplayFast.packedGroup 6 0x111a23ccbf308f317dc5fa4475992611d63468c9488db1a2454f44679522119e17e844688bb153c53c44578bde115e2b38606889f0a5c227c291089f0a64227ca9b089f2a0c227c9e5087d112e54d844b87b610fa224c263089329fc224c2650893254454b437386320dce556831085fb254c17ec373152d089617a822585fa2a720e6c1cd0449111e4dd8a90885b29f4216c067085910fe53a8a9a86db20041b6443b950210ee0f4843b84b20fba182cdd5060b201c6eb42f99bce0be66f482f985f20c161828a9c87c30f84548442183d2108612c822a8837108420d443980e6093a078ca7d01e30f0c078c0f1087302841fe44378bca10de2fa81c4886b132c0e0443380d210b604d83c2884f29dc54d442383e2108e092822288432a3c210cb0b1099107e54d841f94e2107e5928a76883b26dc548441b90922a3a20cca711535105e04d8a7887e7181453d42ad855a0fca20ac8631209104e39384138e460b52208c78b150508a61148a8087ff29fc1ffc57f07ff256c35d43fd817a0ff606181c087f72a5c1fdc8a507f70d4450843f993020fe642f89b687ef057c1fbc151038d0fd654083f583d208a2156c2ab055b1f2454242a7854e0ab615683f5950e0fce3e88a8281db01bc07643f1952e0fc64f18a14823f242408fc11f12090fbe096822a87db055c1f6c15d15390fae1a283eb95ce0d0a1edc3db07d727cc54143e9937a0fa658e89b487cf29f41f3c06901dd0f9654883e587720f964da83e5936e0f9649f83e592ea07221f1c85f07c7219c19fc33f151d0f864dd83e1965a26da0b6c16d038d0f7e50f83df899a2a6a1a0c341151d0f765098a9687b70d441edc46d152d03d607a8a7c87b3183453d43d7941a2a5a127c24f15050f564ac83d592a20f4e2568a9687a30a2454243bd877a0f461db83d1920a0f4642f8a8e827f29fc09fc13b027f04fc1e8ca79079b15d435d430f889e0c3e1878a968797013c0e343c5952e0f164a78a0c878703b453e43bf952225fa18bc31715190ee64c983b9931607221aec68306b90ed63908a908763148c1d5c29705a50e9e4ca83a7932207221d2c951074b254c0c4c18914fd08ee11d8a9687370e6c74043a3873639fa1ccc3991dad0e861cd8e82873f0e6c742439d87323b621cdce7b0737078c73e43999da60e660f28ed486d31b641b4437d86fa3a621cbc37d1d2d0e561be8e9a871b0df474e438b938a0e2e4e3838984422a021c3c00707dd0e1604481c084a7094c541438395020e0e2268220863f0c7c546418b831629fa18ec31d15190e0642d890486370c6c5464201950a080654182018e8208020b4c68d02d305a4541437f917e0dfe46381c484b72a0412dc25b06ff07a4115437d9d260df60028e9486f729fc1bdc57506f71984362437788aa0dd64e98a808333066454240b78a2e02de05b851a86e710441b9c95914fd0dc65088a9686df23a40e2436d93860db6469888082172a6c085ca75021729cc085c10b06db044c54f436b94e62a6a1b4c6d103910d9e4528a1086c7001c1b1c97906c50d9605181c686c7200c4964361936a2a421afc8e103890d7634581c886b72a6c1adca4f06b723f45394359943629ca1abc6d306af1b740e4435591c20d56460890a86a327b41a8c9e706a32a0c1a8c47515350d3e548834f92ae0d3e43189b2869b19ac1a6c65d03910d2e25f834b945e2a6a0cac195069706640e343498a3a2a6a1a3c1e5038d0cf6548833d93260cf649f89ba866b089c54043338a362a6a17dc86305f7219c17dca8d05f70e3c17dc2fb06210c96431832584660c961c78a8c86432a0c190c25d0643057c128431394222a5a188c32115190c3e4e7830f88ba2a02186cf431ea500060008e54860f000472942f380023942178c0011c9d0bb60008e4c83b3076468342eb83b23412173c1d91a050b960ec8d0085c7076467f42d983b233f2009c0131921087e10f8c7a85a3087c63c42cd843e31da165c21f18e90b1610f8c72842b085462c42c3842a315a160c21518a90afe10a8c52857b08546284017802e311a159c0171889084e1098c28854b084c61341cb83962ffa151c1cb17f908be1178be2853b08bc5f04217842e2f4a14dc21717a1074e0e98bc28507074c5e040c7818e2eca112c22517410a061128b9e839b07345c7427f839a2e32010c02116c509de0108b60841f083c5a84275841e2d3a139cf45167509c654a8a3084bf2a544ec424d951620ea125ca8b10210926549847884032a4c100401b9512006a123c905048f241c123c119048f2cd40e2422b84562a02017c02f14f109161288a8284870a441284191832229fa11fc09f047f026c11fc603047f15dc53c423d952e08ee4f28a0e84730b4c54342358d0a08d634781c884672a34119c85f0467219c119ca8f04670b7c18b423184ca08c6131823194f608c654b823194fe08c6452823192a22832116ca91045b217c116c981136508664e28219938e089a000ce490003000472541d999f207660ec8cfa802f084c00bcc2d002f005c10c42138396084e109822c802f084c00bc0171805072e11781cb83962f92109c1cb0427084c5f4422f97ba08be5ef809f813e08be53e822f8ba629ea04fc09f045f29e4117c5d914f508b6600822d9812304a0e5c1cb045b085c5ea41cb839608b60e98bc48397)) (q (ReplayFast.packedGroup 6 0x164426842bd8b120af66bc858c853b35442c941d983b2152214dc2eb0af90a0e173858285030b942cf427f85c6168213bc4d504ef338c16c422f98c20b1210bcc370579031e063822e83a7074c14e40c7818e085a0e9c2770535031e06381d284ef0a0c13bcbb104ef0a0413bcb7504fd09ce13b827384e62d3225cc3df097118464518a8c8c1f3cf4307cf41061909462018250870719ec1c1452d8a5a29fa256c4ad15010a6614b8298895312a4540442388462a0209fc12d027d0db60f0836c87df0fbc54043f987f22a421b3c367152d08ce43182328c1b0bf44ae4227844e2a021f4c3e915210fae1f58a8e87630ec454340b7816e2a6a1d4c00507510a361468a84850f0a1c54245178a2e2a6a305c9bd152118263f88a868c0f075432446058f3a2a1218cc319151912ae2558a968c0729bc54d4027804e29e20c7c18f14fd06360c68a7e830f061c53f45f18f0a2a0a2f5ca0f152d178e3c68a828bc31e2c54145df8f0e2a0a124c35104911776004896e8bb7076c32d45c38006170a2ecc1e31119146628c8a9a850b0a1454245158a2a2a6a2eac007125915462a88a788447088c54042d785ae2a1a16ac2d5150d174e3618a7e895f12bc54b44b389662a5a2e7ca0d152d0b3e1678a8685a70b4c54345cb8d7a29fa2e0c6c514fd16fe35d8a7e8b7b1afc53f45598ab229e22ddc60314f516e63058a7a8b6f1b0453f40f381e629f21a1c343151d0de60f08378868b0d1454740ef81de29f22dac60914f500b60168a78804b009453c45b3904e2a322d8c823151907be0f785b18e822a0a2d7c57914f516b64a383dc8b57211c547434b87be0d2e1a58a8489e72a44279c9b309e713cc4db448983c2220214fc291053f0a7c244ca850913287454d4251950609462048251891209461e582508b53265c2d4c999153d123e548848f90c6123e4aa89b286a30d44247440183ca1002010c02116f1169e0108b7689ab135468645a189aa343a2cfc4d51a2116666b38d6a8b2b359c6b645939ace35a22c8cd8f1b25163e6c78d948b1b363c6c844d189a2368a2c5c4d11b4916262688da0899b133473a4587899a39ca1ddc3bb1d4916161dd8ea2898f131c76744bf897e3b7a25dc4bb1dcd0dde1bb8f10890f121c78c44b5896a3caa2c1c4d51a2515f626a8d148ae7359c6b745719ace35c22b5cd671ae515a66c78d968acb363c6cc45639b1e366a2b0c4d11b4d157e2688da88abb133473b455b899a39e22abc3bb1d4d15561dd8ea88aa7131c768454f897e3b822a6c4bb1dd1152626a8d168a8713446d54541896a3cb200bc017191914fe1bb8f128a7b121c78d4013802632aa297c6e10a5f1b540e4452d880a14b60af818e88cb0494232c135038d0d46232835186a22a5a220ca9708832294508443d887a110622081c687071ff41c1c97b12590a261fe8288861f0c3c1c1c44d14190886540822184420e0e1c1852d861e283228dc51b152114a6540852981420cd2258c4b1152d14864508a7a85fb0bf4548451d94fe147635e851d81f61aea28dc97f0a37135c4d9451393662a42287c13314f114361dc847a8a1715d453c45098af614262b68a9e8487090c541450384ae140e14882d4895304ac254429985220a6614c85039536140e541850393ca29ca27ac8e1121113ce4a583b889e31ef454044ef91260dfa276c50509db2a6c276c2a1089513ae1c184eb809a0cd2273c3cd14fd139604b81c087b714141edca9b07b70f6c272c2a114e500ce01981c089c704ec53c44df8aa629e2150c2a109bf1f8c54144dd952e137613484dd881e12aa26cc26309b309a426cca8109b3271454b44d78e4e2a42195c66d0657199c1c4432386460cae1958a9c843f15d410fc579043f29fc10fc12d043d0d3e575834f869e2a32159ca7b0567180c159c3f30567174421b4275889209d64a8827585fa09d653f821f83a2061a10ac35d0f15083e6048c108027004c00bc21f002f005c107cc5f18d50086010820f841e085613982159672085659b821584ea08565a4821595522d2a00bc215002f005c159c2a50567306c159cc1905670acc26bcc3309af2b2461a44d59522135668584d58e4e3422268c4d109ab2a1426ac4d509af2a1c26bcd9f09af0a646ce44d189a2135e54d84d79b3e135e3ee8d9c89ab367c26ac2ad1b3913466cf84d1854e3672266ce6f099b078473843bb8776133654784cd91963a821ddc4cd077729f41ddcea107770eec74f44cd9d42133646c8e9e898f3b2c263c0071d9912fe76e84bf952212fe17e8eda89773b8c25dc0091dc912d679384b59e5212d625a84b9944e2a1225acf29096b0f7c79343779e1a0dde25a8377952e0dde1bb8f0e896b3c3425acf0f138d121e78a84879e2e121e243848f87b62a6a243c487091f123c54b4227844e12d65668222895b0964256c1e9044d12a60f88222894f171c0e2449f8d362a7a0b1c35102c72794199415982c605660ac8a9c893b375424ec7f71bad126e6f3849b9bd2126e40d849b90322a7a24cc7891505125e00281c483fb1cd40fec1fd1505123e78a848f88ca3c5a246cf391e75121e78a848786a23c5a242ca97090b0984242c469095d0a2e1458a8482a7181c53d414f82a6053e0a78a9c86030c0454e416782aa059e0b381c68907107423ecb17137911ee548847b92a2) (ReplayFast.packedGroup 6 0x8616580218042083e1d0820f859a083e644820f841e0d861178361996e0d862818361898e0d862d3836185a20d86645836199420d8665e8361802e0d861618361994e0d8665f836183b20d8666c836189a20d8630a8361890e0d8666a8361899a0d8669683619a520d8629f83619a8a0d866a083619a7a0d862b283618aae0d862a983618a860d862ae83618ac60d862b083618abe0d8630b83618ad60d862b4836183f20d866f183619bc20d866ef83619bf20d866fa83619be20d8670983619c1e0d8670583618b160d8671683619c5218d20accb3306c1053e0a7815982b2071a040c081038118ee6fd863b9bee18ee30e863a8be717cc54f463d927e18f64f08a168c77384c31dce0f0c7738ac31dce270c6b162431ac5870c6b398431ace5f0c6b187c31ac37d0c6b3afc2c745b18b6229fa0dbca91036f24fc0dbc447036f06dc2f545b187ee16c6130818e8b5f15dc2d84047808e16be2d78a788c67241c319c123048d18be1c9862f914e2a5a311ca7b0c4715fc1f9458394fe160e33984e685db0bb472d457d9c0e38922b9ce071c3d15366ed8dec83a7074c6f942c59bb637ca0f3c2c503cd0af615e81e68a8734e42a6429d9a720a7213fc27f1a3d09de13b8d1e8a7f09fc69243838706333229eccb31999140e6598cd2897f321464c422f990a327a10bc217045d12ee2c184bb8afa07de2b981d383a607de0fb82c5858a12862a184a18a7e121e29e827f84fe0eee25f838389760b2e165848684a3128412842cb8776083e10782ca857f25241c1420f841e0afa1cec503150d00860108622818f0e7406342a3873a0a8a0e5c39d039518b61ce86228b070e742c1457d873a15f22b9c39d0ae5074e1ce81d283ef0e740fb42c5873a0b122a1c39d0a8514fe1ce853e8a7b0e7429e427f873a09fa25fc39d097d12ee1ce84ba890f0e7424343bb873a0eea165c39d05950afe1ce82be839b0e740e6439f873a0e7a107c39d041d18ae3f588fa8c531fac41e44d391f2205223fc9a112bd0f3e4d08812855f28d45194213855e11fa068c3cf01a1007e1e7801e8293134c0a441cb8396084a311c1cb18450a8e1518622839b073460f439f873e307a063c0c7183d188e0638c24841f031c10745418a823cd22c9c5931e69080e77c82028b233bec2c8459f9df216421ccc3991de1163e2c78ef0871b0e342cf458d8b1a167a30fc38d1d6d000671880008b1738c42c5461d9c5e162a30dcdff1c2d185e6fe8e168ae337fc70c400b801637922aec5711bc90b9e2ae82e68acb15742b2455b8ab6159230acd311a91184e6978d4889ab34bc6a541d999be07621d1ccdf09a9004e0098cc48587004c66142a5854a0b0a109c2130745169e15283a2839b073460640c7818e30321cfc0c7073d168679b8f3a84e72d24139437796920dda2cacb4b06ed0e5e1cb8eee872b0e542ca459f872a3ae21bec3951d650bae1be82ea8b330df4757459586fa3ad2175c2eb1d61031e0638bf88397031c0e541cd818e07322a0cf250a81164e7918540896b3c8425a42039e0a080a2c8cf0304050826780820887333b141cc458f9d860e621c6ce6507191636731838c8003391c000458b9c8a0002183ce43060d1626720830685e738fc17945879c7a0bca178ce3b05e1161671c82f085db38dc17645838b0638822bec57d1c11160e2be8e048ae715cc6f7457d8ae637aa0e9c1d31bb915ce0e98dd88017371400545719b86002a0ffcdc103fd15ae6df81fe83f736f40fd45699b7607ea0fccdb703f107de2b481f683cf36cc0fb41d383a6079a2b4c1d31b690b9e6c682e68acb362c17342e59b120b922b1cd8705c90b8e6c282e28ac3360c17142d99b020b622afcd7f05b10b162af82c4857b35ec16241d383a60af22afc1d31af915766b2856a8ab7358c2b545579ac215c22aacd5f0ae1154e6ae85728a9f356c2b9454d9ab216522a4cd570b29150e2a18598853b354c2cc41d383a60a722a1cd5503a7074c69b453f9a76074e0e98d1c8a7b074c69041d999ea076226accf703b10a6e679829a89a333c414d428399de0a0a266cced05050a066758280898f33a4140427f898e09fa13bcce504fd074e0e98276898f339c0e9c1d3199512fe66781d383a632c225dccb503a7074c64b44879936074e0e98c828777074c64342d198d20b42166cc6705990b2e1dd82ca845f318c16541d383a608ba1ddc1d318c90b0e62182c28747310416142c1987e0b021d0cc3d05810afe1d082be842f30e415f41d383a6085a1d0cc3b03a7074c60e420f83a630820e5c1cb041d0a8e151820e83a7074c605439f981e074e0e98bf6839b074c5fd4021804207321cec5a703990c3679f830c87373d041864273966e09ca1bbcb3904e5080e101853c841308242434203840614fa104c20906ed0e661cc854c872f0e5c25d43998732153a1cbc397097d0e661cd839c872f0e5c1cc439b9d92154a1cbcec7098d0e361c68554872b0e542ab437d86fa0eea175c2eb0b090e361cf838c872b0e841ca437d87360df2175c2eb072d0e7e1cf8e9087430e84747439b87363a32175c2eb1d150e7e26a839e874313441d0439b899a0e6a175c2eb07451356736855a89a339ac2ae44cd9cd21332175ce670b0d079e6d881e685cf158c2a142e58aca157a171c5690ac10b662c7858a858b))) (q (q (ReplayFast.packedGroup 6 0x1c5c3c8ca8d0f2318bc74447179d0e1c5e4518e888d2f3bb434bc7511dd5005e00b86558d2e195653c86558caa1c5e53f871799021c5e09c8c7e8d2f320434bc67d18fd195663f86558cda32022c0ca7b0b032dcc2c0cb710b0319542c0c58114fd004e6528012854b18b4152468f992a1a3e34b8c9288b31a3c22cc71715190e1e22c83868f1f29fc3c7c5750f1f19a42df478d9206193a3c5c18f0f172adc0c8478993ca11023c3caeb09651e165f9878582da2fd23c0c38f03811dee334877b882e0caa174cdd505d30ba46eb477994fe1de62e987798b961de634f87798cda1dda144c28915091dde53c877580d21d823b7c7810edf1b34122476d8a5e1dae1fe82868a630ddc298c53104e50e1e09a8387881a0e1a3b3c53d04ed1d9604d838889c701bc271c57509c7138c3b04763951e1d8e0e08763875a1d8e19483428ec315fc3b0ca8d0ec315d43b0ca790ec3026c3ae475f80fa0c623aec5810ebb15d43aeca790ebb0b7c012475786821d5e57283428eab0fdc32b46958fda1a523a9c06f0385178635885e08ea3261454841eb824a07aa3a7c34b09d91d36240874d841a09123a5c3b7151d0a8615382a08e9311a4122440b952e102e4f485ea880b102c2024747891e1d1e3908a908e8b24243a2cb2b12151d060f88741825608aa330c66107711cfe21e83488e5f1074397ca571211187e201861f88be0f4a197cdfb065f384c197c58b065f1b0c197cebb065f37dc197c72f065f383c197ce1d065f386c197ce2d065f0cbc30fc5890c3f071c30fce610c3f192c30f473b929a1cea39ec35107a51cbe75d872e8e77279439dc9c1142d1cde18b873785c21752398c42f0e6119fe6f4867f95d2379a177cdd505df0bbc6eb42d385220b4a30fcdf10c3f187c33fce0b0cff163c33fce290cfd1cd664a87358d9a324a399ceab0e673ab41e3c3c70e670f040e0470794fe1c1e1c4870789561c1e33687068e631024398c4510e6304f41c3472f8d8618ea241c48315211cb670e872d95da386a23eca9108fb05e423ec98b08fb11f4279472b86be2422393ca9b0e4f0724393c3b90e4f27bc21f471f86ee1c7e29a82728e3b2a0438ec13307111a9e54786a78b4a1a9a38dc98b08951c5e6ea87178ffe375a38ac9490e2b1ff42ea431b86320c6e572831a8037006c13947139c3a1c4e70d871386621c4e1938a9c880b10140e3471195021c4609683888e1f286420f470d92861c364a581c88e1723bc48442ff9bd20bfe17f8de68e0f0bf42df47059be2382a380c8ff083d0de622983788a6f0ddc29bc53704e51bf63d786fd8f7e1bf654286f987fa1bca37bca57121d1bce07a86f3957603ca377c403151919ce33086738ce61bbe0e486ef87721bbe4a184468dcf29fc373c5c10dcf16fc373c94b06b91b962e086e5962e16f2371c3b9088d1b761a983108c0f23bc30340ed91a203b646580ed919e03b60768a8e8db3123c54643ad875a1b661d981c08daf288c36bca190d411b4e70e86d3865e386a368cb29149d1a9e54786a790b61a9a366c2350d9b00240b442bf800e0afa1eec93f07bb27a41ee46cb8ff61222362c0610d8b019454e46c39d561b0e4788eac816302c41a246c1869a174a35fc2910d7f1ebc54246bd86be0daa150c2a115351ac634e86b0865b3874196c32d1c351aee03b824e8d673254359c16719251ac634b81c88d53295c52746a78fea16aa352cef50d4b10f477946a391962a3a350ca9b0d430a5c542469f94fe1a7e2e9869f960e172a34dc9710d3725dc1ae469585420b5a349c59f0b251a461148691835a0a2a340ca8f0d0338d4340c6810d1f3754347c2e11bad066e664819b8336331a346c0e10d1911b6343846c8d1b034c24c46819bbe1a062c486819bee1a0673086819c1e1a0630f86819c4e1a062c7867f8b0e19fe75f867f9cbe0df233bca7d0cef0ff4079438785ba0e1a01dc2430077093c01dc011007700ec54e437985b60de233ac8a5077919c6540867184ae0fd21b9c373151918fe2df863f8a3a18fa323c35f0c8d19be42c89048cc70d7c485465f80f60c62036c31d00db01b418b465b824e091a32cccc90cb314bc663407f8b8e01fe2eb835e80572a04015ca8300570964015c4c5005707a4015c3f5005708ac015c4590057116c015c3f70057094c015c245005700ac03fc07f0381195e02386578aea0622222cef5088b3bcc222c4450caf110c54e465596e219560238b7283fb34640fec1fd1a350e9e77a83a7874e3bca329cc950ca70584649418d830e0636567818c86030bdc180435f91ce0d7a328c5b502db02cc0b6c0ab0381044e42c8113920e044e08989be82d305a40b6459b8b3619461ab87088c9f027c327c09b0c9f142c2dd464d983619360628c188c9737a4325c3031bcd19261278649814e094a323c90b0c8f2cc44834645807e05b2321ca810c870e24321cad70445190654086418cd21906336864194f2190604d82228c7f06bc1dc450d8cca143633d83b881fb19ac07ec65d0a1903ee07e80fb81f617820acc159088d041608285f089bf29e426fc4df0c7f2c2c2ac463593ca126230aca810c2b09641fa41eb83d608aa2d3c09f0b4f026c22e44a78bae129a0d8c3d7036306c41b8453f952e14fe45583c4890f01fc1294361881a0d8620381c6841f3bd4107c99b1de5) (ReplayFast.packedGroup 6 0x1143ee4667828a199e333822a832306440b344279536109e1bf842793c6109e4738426900f29ec403c8a50b750fb623285b0824f0fcc093c5bb024f049c253403d950a00f60f4803d87a200f601e83ec900b2a5c402c40f07a51a4e54d86938b421a4e10786928ffb2a043fec1e90ffb12b43abc52909c917262e385c98b921d5e0128a8081032a3c040c0b5010302fc3ab407780ee02023fdca7b0ff710dc2da4405919e10520c8c0090d61062653f818984ce06260c481918322101609284048bc3178454147f7851a1fde05d83d08feb0a2c3fac08905191fce70187f38cfe38023f8c46b0fe30e3c25747ef886e1fbe54187ef892e1fbe1fb82528fdb2a14078ca7d01e303c43f6c3ad0fdb0ecc3f6c0970df11fae54387eb84ca0b3a3f2c461153515e653f85798aee15e62bc87e5951a1f7620781868fb729fc3edc5bf0fb7135c3edc729059d1f661ab85da8e97168c3a5479795361e5e2d48797953e1e5e47586028cfb253c289459194f6164644a85918bea16d21cbc3970b21005e00b8cc08cf3005c65f41cb83961e5a0a2c67d028b29e40a2c1450cf319e4540476f86a21dba339c673152100ae261802a81fb2c4c07e415982b22a423a6cadb0e991d2e3a58a7c836f06dc54b43ab87562a1a0f5c1eb15010f0e1e18a7c8e831d045404747877e1d1a1bcc39106f1187e30f8a96870f10ac1c3478b8f1629fa3ebcb1f149d087610e8a808de71bcc53e418d831a29fa29bc53714f1130626084f68fa725443e8c9e5142d1b963728a7e8f5325442e7415990be0566279815992f205664b98159877205663868158893b382c24ece0d093b1ea4701436f91ca0dba22ac2ef08ab1274547437588aa0dd2353ca8f0d4f232c353452f8a5e1c223c4c789152d1f3e68c87cf83de346a37cc6f914f916f62de8a7e8f9b271c3e6c9c504511ea670087a98cfe1532154c351055310dc154c12905532a0c154c1c505530964154c1e905530aa43d447cb95061f2e21b85de8f93397c2e547c7825a08a2082ca83020b2794082c1050c691f1618387c58b961f1672f87c38b0e1f0e17987c38e5a388a3e0c1a1068d18d631a8a828d7729e435dca8d0d770c4435dc3190d770b8435dc57908b910ce2198a7c804b29e4012c133004b01a4012c045004b0b7c012c09b0049190603c86ba8273190409cca7f027304e430a4393952e0e4e1338393872612aa3d9ca970f67099c03841f588aa07d2018c03103810d2665b834999720d2665683498ca612fa051c0a70147028c1a44767914a29ea038c4ab00e301c4259439992fe2a42120c351048309042ef438d8c3a0e36715838d8b120e36730838d9c4e0e362c3838d9cbe0e361c683999c460e662c283999cba0e661ca839987321d9e75d8ebe82db05b412743478cb20d1e3d3834685b3157c16cc2d90ecf35dc3b3c29d0ecf1b6c3b347999d7a1e661cb8ef6859b0b343cc41a7834e0a1a36dccc90db71b6c66345cb9cc2172e1c685cb86fa1eca2dec5cb0b7b2c4c2de47bb92fe2a42125ca8d04972a3c125c2e104951d96540876582661d923dbc2fd08b3011c0c342ef85de116622c8a788f6b0e343dac3950f673afc2c747b1992a1ec63588c928d7b2a6c35eca1d0d791eae1db84f68cab16ec32ac65507e51ea62f3824e8e7316ec39cc0d307e50fb606083ec83fb34640fecd1b03fb07f439cc73915091e9e66487a7998e1e9e36d87a7834e2a122f1ca830bc7178c3d3cb250bbd1e8e4318a908f3f17ac3cec77d07e51e6e21884f68eb305a464944978bce125a336c09f0cdb19b43acc7590711125e2fc8497892e05b238bc86715211a5e04f86978cda1a5e3ac822a8cab034c32a46818efa17aa32dc0d30cb7218c32ac65b120d0d960278364879b0f3453f463b943a0daa2c0ca810b0304ec3b2432f8e2e0cbe34b832e89771a5c25dc7170c75128634b84a18e2e1a02010c65500431c5c010c58100431a5c01043958e2e0e52175c71705d50eee2c083bb8caa12ea0fbc65503ef16040fb43a38caa0e8e2c084a085971604165c6550775076632a81d98b020b2a009c01303b10e7e00983a2818f160406342a38b020a8a0e6c58103990b462c0839e845f195411741cb83960b42316c5810c59163638b858c83a719540e9c58103a50e3638b838c87331a5c1cc44bf8caa12fa2c7c6970b1d0e5e34b839686fb1c5c1be45998e2e16621c1c581070719541c141e78b02079e32a81e684ff160413fc65504fd1e6632a8c888f2f19546454017802e329a3b2c76515011dee3bd87978cce2a021c9c3930c210e06465838088ab271c22ac455152d1e561a88795891617aa09cc67d027304e453c479395221e4e4a8822c86d30da454246e395221b8e4bf86e2846b0d7411ac23504851e4654b8791912a1e464f58312878701a41e1c3b707851d2e035874b8b4a1d2e3a583c286cb02e41b2478194f61e062e687818aea16ea3adce1d0eb720cc70d45738ee20fca178c58505e30bc42b9c72d0ae518c602081c685872a5c161c4dd05870e443c042a5813e0a9603582a58c6203ba10ec25707e907d604f81f58eb61c420f7c1f503df07bc5424013802e004e1618013995e004e656801380260876649821d95a232520e5c5810397072c10ecc35043b30cc10ec21d05491cb6719872d8e5a38d238bce870e2f)) (q (ReplayFast.packedGroup 6 0x4e009861383fa184a26ac1fd09ab004c26a485783fa348a42ac2e91bbd214e40e8e5c802f005c66c41cb8396328a428c01719b521360fe8d26909707f4695484985d23782423c2e91bc5211640e8e5e90872074730484183963282419cefd0d251e1e70787879be21e1e716883289631e1c258483d90be20f648288ca824704dc091411f9212047e08f883d826e07121b9c07b06e520ee6fd883b8ae212ea26ec8a109bb22a426ec4dd151920e61b2851e86df0dbc28c4815876e0f9a192ca79064b0d7c192c647064b241c192ca8f064b08cc192c325102b0b7c40ac39100691fce33d87f38cca072225dc81d097737ec25dcdf70977385425dce2b0977162425dc0010977172c25dc4bb0fe7397c3f9c7f310291d5e54687579c061d5e32582f28c131d5c19a42ad855a1822243c48704890f1644f83c4906b0ff441ac3ad01dd14c675d85318d861f1224dc0130937072c24dc01709370ba424dcc5f093707f424dccd90937134424dcd2b0937351424dc62d09370e8424dc2cd0937328c24dccbb0937335424dc4cd0937349c24dcd410937155c24dc563093715ac24dcde30937327424dccb70937334424dc4c70937348c24dcd3d0937154c24dc561093715a424dcde1093719fc24dc6130937159424dc00b0937186c24dca790937031c24dc217093712fc24dc53d093709dc24dc5430937157c24dc1f90937377c24dcdf70937383c24dce2d0937000424dc7c50937382c24dcdf109370b1424dc49b0a630af4298c53107451d663ac8c949067382c3e2c81d0f891fb63d787ed8f7e1fb2418ca871063098c418c1d105ad0bc62be82f086ab29ec1aac8cf06ab0d54418c7fb10631714331482f839620be62f882f83fa20be174882f903a20be650882f997620be66a882f899a20be693882f9a8220be2a7882f854620be1d0882f859a20be64e882f996e20be668882f898e20be691882f9a7a20be2a4882f85c620be2b4882f9bc220be542882f9aee20be326882f8abe20be063882f83f220be10b882f9bbe20be25f882f9bee20be29e882f9c1e20be13b882f9c5a20be14e882f800220be15e882f858a20be70587c59c521f12416ca85105b07cc05eca85017b02f41e847cf86be1f3e536868c8f9301ac3e4c5a50f9303c454746db8c961b6e17f86db88ca1b6e3e4838885e7072c179c01305e7005c179c1fd05e70ba4179c81d05e73364179c4d105e734ac179cd4505e71354179c56505e71574179ccaf05e7328c179ccbb05e73354179c4cd05e7349c179cd4105e7155c179c56305e715ac179cde305e7186c179c22f05e732dc179ccd105e7131c179cd2305e734f4179c55305e71584179c56905e73784179cdfb05e7384c179ca7f05e70e7c179c55f05e707e4179cddf05e737dc179ce0f05e738b4179c00105e71154179cdf105e71cb4179ce0b05e50e7e0fe839e8cf3149433cc8a50bd5085610a8a8288ab072c22ac01708ab004c22ac81d08ab0ba422ac1fd08ab184c22accd908ab134422acd2b08ab351422ac56508ab157422ac61708ab32bc22acca308ab32ec22accd508ab133422acd2708ab350422ac55708ab158c22ac56b08ab378c22acdf908ab384c22ac58b08ab29fc22ac22f08ab32dc22accd108ab131c22acd2308ab34f422ac55308ab158422ac56908ab378422acdf508ab383c22ace2d08ab162422ac5cb08ab397c22ac58708ab38a422ace0b08ab37c422acddf08ab07e422ac55f073f15241cfc543073f35341cfc277073f194c18dc4bf0a790bbe18d8a8c8027005c009c39f0027004c177c6db1509004e00b8013873e004e00982ef8336338200bc1cb002f005c177cca105df0bbc22aca8308ab19e422ac65319590bbe0e582ef802e0bbe65082ef8cf20bbe23a8cae83fb07f4177c7cf15010ba622a82e9951a0ba617782e985d22a3a1cfccd9073d16b654b85ad938216b2123c8e7048d1ad635a882d808e06320e5cc5f039520ae151882b874220ae160882b986620ae32680c6860b29ec182c1c5060b10dc182c89307e50ba618282e985d229e201ac02d006b00d40e0482992a22a42413c8cb149d048e09181c4904b3aac412c36f1d59208e26688238506208e67088238336334233fcdfb0cff384c33fce150cff380433fc67f1be91e661be87998b321e6675f87988a43148432a46a1944a1a8650d86a0870314841c047c98142139239fc73f15350bce71382f39c460bce18382f385e61f22410ca8510432a04410c22910431ff4410c52910430ff4410c4651043133c1e8481f8d262a4240ece59103b1c5c72b481b85fa206e20785ce90330d4440cc9e507a50cfe207833e8fab1ee43eac7af0fab0eac542433f867e2a4231dca9b0c771f5431d480d901a122240bca7f102f061c40bca91102f103c19fc863151902c6058833e902b37c440ac587102b3844713481385fa204e50384aa85a70b4c5434811950e20461ce881185aa20465418811852e20463c48a9a8fc713141e8451f90be24121b2c8a514f504a653d8129952e04a644a81298b6a04a6094831281072a5c03cc8a507ad00be541802f848a00be1fb802f82d2174a013c02f004f2ab40134031851600c61e8803186ca00c628f8031810600c603c8030855729fc155c3f70f150a9e15582a7854e1f8e54187e38fc62a6a407ca7f101f) (q (ReplayFast.packedGroup 6 0x10ec2fec8310bfb2a0c2fec2970bfb1e2454d45ad9aee16b654285ad8c9a16b631685ad874216b616685ad839616b665d85ad90a216b626885ad909616b66a285ad993a16b665b85ad99ae16b641185ad909a16b66a085ad8aae16b62b185ad8ad616b642385ad802616b62b285ad8aba16b654b85ad9a9e16b612185ad8a9e16b61a885ad8ac216b62b485ad909216b66fd85ad8ae216b618985ad8bfa16b645585ad981216b65fa85ad8b5a236670188d9868e2366709882e854b234415248d78f22235e1bf88d78a7e235e2e48a8c91ab2fd446ac86b11ab034c1bf48d381b61652466c8cb119b217c48248c9914210520d2c19d034b0694464c2f903f9230e54288c38c9a230e06388c3842e230e6bb88c39a6a230e31688c38742230e16688c38396230e65d88c390a2230e26888c39096230e6a288c38aaa230e2b188c38ad6230e42388c399ae230e26688c3909a230e6a088c38a9e230e2b088c38ad2230e42488c39bf6230e70988c38026230e2ad88c38aba230e2b888c38d86230e75d88c39502230e41788c3897e230e3d388c38db607f2198ca8f066338d4198c71309750c9e64a83278322324a0a7ce1d029f386c0a7c6d3029f0cc40a7c327029d23063d386b2917b18b445ec3a1117b0b3445ec1cb117b32ec45eccd7117b133445ec84d117b350445ec54f117b1b0c45ecebb117b031c45ec82f117b085c45ec7a7117b071c45ec4bf117b02a445ecde703f922ee6bb88bb8c3622ee65788bb94fe22ee41788bb907622ee36986b291730ca41d448b7897e07f245ac3a1059922ce19684ba88e304d4238c25908e31194238c3f708e311c4122437d8e660df60f08824863737dc18dc0130637156c18dc0170637134418dc84b0637351418dc5550637158c18dc00b063737ec18dc57106373bf418dca91063712ec18dc37d0637167c18dc2bd06370e9c18dc29d06371a3c18dc31b04ed22c6465851e8d4f2a3c353c9890d4d22be58283f2915b21b425f4531986a20ba1e2c3c5152d106654d841986be10620fec50303fb131c0fec85703fb34f40fec54903fb0b8c0fec1fd0a6315a429848a7905e167a20cca9b08331064453c603114f286c453c9f10389091e123890691471ccc451c0031049227e2c388448e8b085c25f4325813e0c9653c83258e8a0c96468832589de0c923a2c35f0e8b1cac3a2c6630e8b1d1444fc33f113f22a444fca8d113301141194895917e225650d8a4e84d309a444ac1d105a900d653c803586fe00d6277803583c600d601a865491231804331488f81de223e4688662806b012401a488d80f60702192c35f064b29e4192ca8f064b01a4192c907064b0f9c192c717064b218c192c33f064b2a34192c2df064b0114192c345064b021c192481d867e2072419c8331521220671a8881951e220604788818da6220635288808b632fcc2d8c49717e910be214842f885e16c2445c3fd07cd21fe29e887f83f221fe13b887f90aa21fe14e887f9bee21fe15e887e910f221c541488988d622261c783d2910f22a4443c5fd110f206424c4531909214c60fc85319bea14c642a85319c1e14c66f885319c5a14c21b9ca8d06e70e3c1b9c37307a522164548885914a0f4a029c28700a7014c1e845319c1614c2441cdf710f91dae22f876b88c21dae0ca876a90f72a1443dc3fd10f5220625d859e90ff385443ec2c510fb384443ec2e910fb38b443ec0010f8921ee144887b80a60a1a43cc58510a521de2a788778aa621de6a788779a7a21de23a887790ae21de25f88778a06131a43ac569109120ee657883b94fe20ee668883b898e20ee42b883b9a7a20ee2a9883b873e20ee2b0883b8abe20ee2b4883b83f220ee424883b90aa20ea430ccc910c3331c430c1a510c121ce263885690e31e9c438c455103d21be604886d818e085a3e0ccc90f831f04663486b97e621ae2fc8bf484c3118c130c26107a521a62af886783f22152430c19d153921762fd85de90b7210442dccbb10b7214442dc4d110b7212c42dc2a310b70e8442dc2cd10b7327442dccb710b7335c42dc4cd10b7213442dcd4710b7135442dc55510b70b9c42dc55d10b7380c42dca8d10b72a1442dcd7710b7193442dc56310b7031c42dc56b10b7085c42dc84710b712fc42dc61b10b7140c42dc61d10b7131c42dc85710b7350c42dc54f10b7158442dc56910b7212442dcdfb10b712ec42dce1310b7215442dce2b10b707e442dc58910b7157c42dc38d10b7152442dc84510b734fc42dc58710b709dc42dce2710b714f442dce0f10b7331c42dcdf510b7069417c4027804e29e240ec2fd0a250df6162837d9c220df6174837d9c4e0df63e1837d9c460df6422837d8b0a0df61be881d90a6207675f881d8b32207675e83968c270d7436343979dfa0e5a2e5cef50b3d127654b849d92a2020a174c2e909390b3662f82cc871b20742e542d9903a0e320fec1fd05b10cbe40e832e89432074250402198be00861748021903a00821ddc2e9077707f41ddcc5f077507de0fe81f798be07de17481f6874707f41d1cc5f07450b2e62f82ca83b3317c0ec42ed903a0bb210bcc5f042d002e174800a8a9b0ba42a6458d903a16320e9c1fd03a7317c0e942c585d20b121c1cc5f0705079e0fe81e798be079a2aec2e90ab909fe62f827f83fa09fa13bc1fd04ed) (ReplayFast.packedGroup 6 0x157413dc27d04f709ec17cc0ef05f3331c17cc06f05f3338441d4279919609e6547827991a209e654d8279952209e65408279813e09e6219827994f209e62e38279894e09e6277827983c609e633b827986f209e6546827990c6091a02dc05b04f329e413cc32504f30f9c13cc0db04f309e417cc59505f3331c17cc1d905f3334417cc53d0501016e53f805b9196016e547805b829e016e71a805b9aee016e009805b995e016e61a805b950a016e326805b8c5a016e1d0805b859a016e0e5805b9976016e428805b91aa016e063805b842e016e117805b996e016e66b805b8536016e425805b9046016e426805b9a8e016e2b2805b8aba016e6a0805b8aae016e2b1805b8ad6016e423805b8a9e016e2b0805b8ad2016e424805b9bf6016e2b8805b8c3a016e1cd805b8d26016e468805b9536016e361805b9d76016e04f805b8b8e016e253805b89de016e123805b83c6016e431805b87fa016e546805b9c06016e143805b81de016e709805b80b60be603082f980de0be617c85fd99c217f643885fd8d6622f21f8c7b907e32a1c1f8c7bb07e30c4c1f8ca9107e314941f8ca9b07e322541f8ca7f07e31ef41f8ca7b07e32a041f8c26307e31f5c1f8c3f10bfb0b1c2fec5ad0bfb29e42fec8c90bfb04cc2fec80f151916b62e385ad8bae16b625385ad9126198a1f8ca9107e32a041f8ca7f07e3027c1f8c5ad07e304cc1f8ca7907e3171c1f8c5d707e30fc42fec72b0bfb217c2fec8630bfb2a3c2feca8d0bfb0ecc1bc45ad8f7616b654885ad950216b653f85ad84c616b604f85ad871216b622985ad87e216b653c85ad884616b626b85ad901e16b654685ad91421052280ca530931108e5488423884e108e5478423804a108e54684239142108a213ca91084f217c397442390c6108e37b83e087e3027c1f8c5c707e3175c1f8c4a707e31cac1f8c1e307e3217c1f8c6fd151d0c4e5488313813e0c4e53f83138f7a0c4e3dc8313952e0c4e54383138c6e0c4e3d78313950a0c4e53d83139aee0c4e797831395020c4e131831386260fc61ba83f1823a0fc652383f1946e0fc60fa83f187160fc64e083f188460fc609a83f1868e0fc654b83f1914a0fc604f83f18f7a0fc654083f18f720fc654383f194fe0fc625683f195060fc613183f18eca0fc653c83f18b8e0fc619383f199c20fc678e83f187e2109e54d842786be109e11d8427883e109e4d3872a87e31ef41f8ca8107e31ee41f8ca8707e329fc1f8c26307e31d941f8ca7907e3171c1f8c82507e322941f8c09f07e312b41f8cd4d07e330d41f8c64d07e32a0c1f8c47907e3108c1f8c39b07e30fc4213c593084f198c24643f18f720fc675d83f19dfa0fc635283f19b5e0fc63de83f19a6a0fc665783f18c5a0fc61d083f1859a0fc60e583f199760fc642883f189a20fc642583f19a8a0fc62aa83f18ac60fc62b583f1908e0fc666a83f1899a0fc642683f19a820fc62a783f18ac20fc62b483f190920fc66fd83f1993a0fc665b83f199a20fc626383f190ae0fc669e83f18a920fc62af83f183f20fc642a83f19bee0fc670a83f180260fc62ad83f18aba0fc62b883f18b3e0fc643e83f1857a0fc614e83f184ee0fc629e83f1897e0fc610b83f19812031a189c09f062729fc189c7bd06271ee4189ca9706272a1c189c7bb06271ebc189ca85062729ec189ca810627098c189c8a506271404189c5ad06272a0c189c1e9062708ac189c133062729e4189c5c70627175c189c31307e32a6c1f8c89507e3198c1f8c24707e3129c1f8ca3d07e30fc4213c9a7084d0c4e1898a828b5b2a5c2d6c8a50b5b1e442d6c6a30b5b14fc2d6c7d70b5b20e42d6c90b0b5b2a342d6ca8f0b5b04dc2d6c4a700490c4e3dc8313950e0c4e15c8313952e0c4e4528313950a0c4e3de831395020c4e53f831384c60c4e04f831383d20c4e115831382660c4e53c8313960a0c4e41e8313862616b622085ad8f060fca189c133062729e4189c5c706272a14189c1e9062711c4189c3130b5b13242d6c6330b5b0a2c2d6c3d10b5b1c5c2d6c0bf0b5b02d42d6c0d90b5b035c1a145019d76140604f850194fe14063de85018f72140654385018c6e14063d78501950a140653d8501986a14061cd85019e3a140679785019502140613185019b5e140669a8501995e14062fe850199c214063f385018d8614063c4850195061406329850183d61406148850183d2140616b85018456140677e8501826a14060b785018b5a140612185018a021a4a3f3c09f0fcf29fc3f3c7bd0fcf1ee43f3ca810fcf2a1c3f3ca970fcf1ebc3f3ca850fcf18dc3f3ca7b0fcf17f43f3cce10fcf30d43f3c39b0fcf3c743f3cf2f0fcf098c3f3cdaf0fcf32bc3f3ca9b0fcf12343f3cae30fcf164c3f3c2d70fcf3bf43f3c8d90fcf2a0c3f3c4410fcf14fc3f3ca8d0fcf1f9c351c8d70d451f9e45287e795021f9e53f87e78fae1f9e46d87e7804a1f9e54787e790be2412087c10f0fcd236e45288db8b8e236e2eb88db8246242a453cef5114d236675d88d9952e236645288d9950a236654088d984c6236669a88d9813e236632988d983d623660f488d98456236609988d9826a23660b788d994f2236635288d98b8e23662eb88d98b3e236641288d98b5a23663c888d9888223661bf88d98fae2366091890a8bfb2a1c2feca810bfb))))) (q (q (q (ReplayFast.packedGroup 6 0x27c013ca79004f0094013c069004f32b4013c779004f1764013c643004f088c013c75d004f009c28eca830a3b353428ec0390a3b1474302c4750c0b11e4302cc090c0b0e9c302c59f0c0b1ebc21945d9995a176653c85d98f7a176669a85d9802e176626885d9909617666a285d98026176654085d9828a176609585d9828617662df85d98d4a17663d785d98bf617662cf85d9950a17666bb85d997ea176660485d98c9a17662b285d99056176606385d98aba176616685d9842e17660e585d9845e176665d85d9996e176666a85d99046176642685d99a8217662ab85d990ee17662b185d98ac217662b585d98ad2176642385d99092176630d85d99bf6176670985d98c0a176654185d99a9a176623a85d88c0b095c302c1e90edd17f633185fd8c8e17f61bf85fd951e17f60f185fd80de17f61fe888e8bbf0fec12245d9905e1766219805f80be228a28fc1e1078d10ce6bb8433802610ce00b843389a210ce42584339a8a10ce2b284338aba10ce54284338c9a10ce3168433874210ce1668433839610ce64e8433997a10ce66a8433899a10ce42684339a8210ce2ab84338ac610ce2b58433908e10ce30d84338a9e10ce2b084338ad210ce42484339bf610ce7098433818e10ce10b8433897e10ce65c843399a210ce263843390ae10ce69e84338a9210ce2af843383f210ce42a84339bee10ce70784339c5a10ce0008433860e10ce4178433860610ce469837c87e31ee4543432595020c9604f83258cda0c9638886e686272864189c971149d065e0608197832e0a32188c0111539034e069831181c2177a183c589060f0c1c188c72d1c4d0c0e421830383ee0c0e0e983039c1a0c0e71483038f860c0e1788303908a0c0e42987b4829f232c28f405b8f72016e543805b80b6053e0a78303823a0c0e291830395360c0e53d83038f7a0c0e540830394fe0c0e131830386ea0c0e3b2830394f20c0e2e3830386be0c0e2938303952e0c0e3b38303921629220a7ca7b029f1ee40a7ca87029f016c0a7c527029f148c0a7ca9b029f1ef40a7c09f029f29fc0a7c789029f2a0c0a7c14f060712b427442f983f20be62b482f990aa0be6424832e84f305bc243414f8f5e2a1205dcb190c09016e02d80bb948e02ee04f80bb94fe02ee3de80bb8f7202ee18980bb950e02ee53d80bb950202ee13180bb80b602ee1ba80bb8eca02ee53c80bb8b9a02ee61a80bb8b8e02ee1c480bb826a02ee0fa80bb99c202ee08e80bb952202ee1cd80bb8a4a02ee54d80bb8d8602ee75d80bb9dfa02ee79780bb9b5e02ee69a80bb802602ee65780bb8f5e02ee39580bb950a02ee6bb80bb90be02ee43180bb8c9a02ee25680bb951e02ee71a80bb951a02ee70180bb8c5a02ee54180bb9a9a02ee1d080bb88f202ee2ad80bb859a02ee2ae80bb839602ee65d80bb90a202ee26880bb909602ee6a280bb8aaa02ee2b180bb8ad602ee42380bb8c3602ee2d680bb8cc602ee60480bb800a02ee45280bb818e02ee78f80bb842e02ee34980bb845e02ee65b80bb99ae02ee41180bb909a02ee6a080bb8a9e02ee2b080bb8ad202ee42480bb9bf602ee70980bb8b1602ee45d80bb9182230a02dc09f00b729fc02dc7bd00b71ee402dc31300b72a1c02dc7bb00b729ec02dca9100b70e6c02dc52500b72a6c02dc6c300b73aec02dcefd00b73cbc02dca8100b7098c02dcdaf00b734d402dc7bf00b71ebc02dc89500b730d402dca8500b735dc02dc64d00b718b402dc3a100b70b3402dc3f100b7234402dc11900b7232c02dc8d500b72a3c02dca3d00b709e402dc2b900b7302402dc0c700b7085c02dc05b0177051405dc1330177049405dc12d017704d405dca790177338405dcb050177171c05dc07f0177129c05dc4ef0177091c05dc1e301771c5c05dc33f0177218c05dca8d01770de405dc3fd0177053c05dc22701770f4405dc28d0177125405dc4810177124c05dc0bb05f33c7c17cc46505f31fbc17cc69305f30c8417cc75705f3107c17cc9f105f30d1c17cc9a705f3176417cc5d505f30c0c13dc2e10621053e542814f83d2053e1828a8280b71ee402dcdaf00b72a1c02dc7bb00b70c4c02dca9100b7149402dca9b00b71ebc02dcd7700b732bc02dc7bf00b730d402dca8500b7193402dc62d00b70e8402dc2cd00b7072c02dccbb00b7214402dc09f00b729fc02dc7bd00b729ec02dc3f100b7235402dc89500b709e402dcc0900b7031c02dc21700b708bc02dccb700b7335c02dc29b00b7212c02dc82300b7213402dcd4700b734d402dcd4100b7155c02dc56300b715ac02dc84700b7004c02dc56500b7157402dc10300b70b1c02dc10100b70ae402dc8cb00b738d402dca8f00b7046402dc8d100b70e6c02dc6c300b73aec02dcefd00b73cbc02dca8100b7098c02dc38900b708ac02dc25b00b7124402dc49500b7114c02dc45100b707c402dcd4d00b7063c02dcf1f00b7153c02dc14f00b71a4c02dc56100b715a402dc84900b737ec02dc57100b712ec02dc85500b707e402dc55f00b7152402dcd3d00b7215c02dc05b04f732bc13dcc3504f7193413dc62d04f70e8413dc2cd04f7072c13dccbb04f7214413dc22f04f732dc13dccd704f70a6c13dc84b04f7208c13dc84d04f7351c13dcd4104f7155c13dc56304f715ac13dc84704f7004c13dc56504f7) (ReplayFast.packedGroup 6 0xefc022c181008b1ebc022ca85008b29e4022c741008b2a0c022c0db008b35dc022ce03008b2a34022cce1008b3cbc022ca91008b3bf4022c39b008b3c7c022c693008b0b44022c481008b124c022c491008b1144022c045063308ac18cc6970633190c18cc13306331b9c18cc6ad0ad9036e54880db9432036e4c580db88fa036e3808312808b2a0c022c895008b10dc022ca79008b1934022ca91008b1ef4022cd35008b2a04022c1ef008b1ee4022c5e3008b36bc022c683008b13cc022c233008b0124022c04501b732b406dc0db06090b4616883198f7236ba0c0ce0303032a340c0cce103032a0c0c0cf2f03032a440c0cefd03030e6c0c0cf1f03031a4c0c0c7bd03032a040c0c09f03030dd40c0c11d030319b40c0c38903030cd40c0c601030307cc0c0c7af030335dc0c0c7b9030336bc0c0c2d10303291c0c0c5c703032a340c0c63303031cac0c0c40f0303060418cc7170633217c18cca8f0633198c18cc5ad063322a418cc00506330c5c18cc4af06330c642e2c2db11190be637982f984da0b5a168c64d05a31ef4168ca8105a3027c168c33505a307bc168c38905a30134168c66d05a32a0c168ca9105a334d4168ca7905a31d94168c14305a332b4168c0db05a318cc168c8d105a318e4168c8cb05a30dfc168ca8f05a3078c168c3791115036e54180db88ea036e42080db9976036e42880db89a2036e42580db9a8a036e00980db9a9a036e2aa80db85ce036e2b180db8016036e2b580db908e036e30d80db8c5a036e23c80db8b8a036e2f280db81b60b4661a82d18bc60b462ca82d187420b4634182d185a20be616682f982b20be610b82f9993a0be654782f99c6a0be625f82f9996e0be628182f999ae0be641182f9898e0be642682f990ae0be66a082f99a7a0be62a782f98a920be62b082f98abe0be2319c8910c670d7c319c72b0c6716fc319c6e70c67269c38746018f5e2a1211aca91046b016c11ac7210469045e4498117822e18062e38601894e18062778601912a18064d6872a846b016c11ac3f1046b147411aca91046b18cc11ac94b046b180411acae1046b009c11aca7b046b1ef411aca81046b027c11ac7af046b2a1411ac25b046b07a411ac291046b10ec11ac145046b04ec11ac335046b29e411acb05046b0e6411ac2350b8118ce30086338a3a18ce53d86338f7a18ce5408633813e18ce09f863384b618ce3d78a848c030fc4300c51d0c032a44300cae10c03149c300c0270c0329ec300c7bd0c032a04300c05b0c03027c300c7470c030efc300ca8d0c0318cc300c3750c031204300c4930c031244300c4530c031ebc300c6bf0c031efc300c8950c032a14300c25b0c0307a4300c1450c03190c300c9430c03252c300c2350c0315b4300ca790c03171c300c5d70c03129c300c1e30c03224c300c3fd0c03223c300c28d0c0301ac297456d828a15b6099856d8b8215b630080e0846b07a411ac451046b120411ac375046b2a4411ac527046b2b8411ac525046b08d42b6c6cd0adb28642b6c98b0adb11f42b6c3130adb1c043a640e1952203864a580e1928603862bd80e18ada038635680e18092038611980e1920e038624180e189e6038612380e191de0386070864781b6191e3ec85a88c870514321ca8d0c872a44321c7bd0c872a04321c22d0c87111c321c5130c872a3c321c98b0c871c5c321c6350c872c14321c78f0c871b1c321c1810c871cdc11a463594f218d60128635846618d602485be8c671ef4319ca810c67027c319c3350c6707a4319c7af150918761f8861d8a3a1876548861d95c21876013861d94f618763de861d9502187602d861d813e187624a861d914a1876336861d866a18760f7861d8c3a18ce54186338e7618ce3908633950618ce4f28633952218ce4a886338dc618ce0bc86338d0618ce42e86128c3b1ef430eca810c3b0fc430ec09f0c3b147430ecae10c3b125430ec3350c3b07a430ec7af150918160f786348bb32a5c2ecc3d70bb304fc1c5451d94f6147654b851d914a147654b851d804e147628e85d99506176602d85d9847a17664a88a908a3b29ec28eca970a3b229428ec7af0a3b1ef428eca810a3b0fc428ec2570a3b027c28eca850a3b07a428ec05b0a3b2a5c28ec2190a3b173c28ec9511521009e013851d80b614763908a908447157c43f402787e2009e54d80278a4a009e54b80279522009e02d802792a2009e53d8027914a009e1eb802786ea009e2f580278f7a009e5408027813e009e0138223827e088e32182238716088e541822389b2088e4bf82238a26088e42f8223951e088e27182238ef2088e3be83f2804f2a6c013c3f1004f1494013ca97004f2a44013c05b004f2544013ca7b004f2294013c3d7004f17ac013c223004f18dc013422386ea088e3de82239502088e04f8223960a088e3c782238f5e088e33482238d8e088e1138223950a088e0f482239506088e3be83f2804f30d4013c05b004f0fc4013ca9b004f148c013ca91004f25fc013c48f004f380c013ca8d004f1494013ca97004f2544013ca7b004f2294013c3d7004f2704013c1b7004f1964013c793004f2a3c013cce1004f1ee4013cdaf004f0474013c375004f17ac013c39b004f1234013cf2f004f3c74013c593004f3aec013cefd004f2b8c013c7bd004f2a04013cd35004f)) (q (ReplayFast.packedGroup 6 0x3764e280dd8f5e037654280dd86ea037654080dd83d2037609c80dd8846037612b80dd8432037610e80dd9566037653c80dd8216037614880dd9386037601380dd8a46037627e80dd851603761e880dd9192037648280dd8cc6037606f80dd81ba17b654685ed90be17b608a85ed810217b63fd84708a4709e4291c7b90a4736bc291c7af0a4735dc291cce10a4729ec291c9c50a472a14291c3750a472a04291c1e90a4704e4291c4230a47095c291c2190a470874291cab30a4729e4291c10b0a4734d4291c1250a472704291c1350a470d1c291c9c30a4714a4291c5b10a473024291c82b0a470b34291c6530a473274291c64d0a47031c291c7bf0a4730d4291c2170a470d24291ccd10a47131c291c8570a4734f4291c64f0a4732bc291c39f0a47157c291c1f90a472154291c0130a47005c291c4d10a47212c291cd450a471594291c55d0a47072c291ccbd0a473354291c4cd0a472134291cd410a47155c291c5630a4715ac291c8470a47154c291c5610a4715a4291c8490a4737ec291c5710a47291c291cf2f0a473c741e6c135079b04941e6ca7b079b0e6c1e6c8c9079b24141e6ca8d079b380c1e6c85f079b2a3c1e6ce35079b0cbc419410b94fe042e4a883cc821323bc084c8eb02132a7c084c109021513a606a83d089b736bc26dc01709b7134426dc84b09b734d426dcd4509b7210426dccbb09b7335426dc4cd09b7213426dcd4109b7155c26dcd7709b7158c26dc56b09b7211c26dc54f09b7158426dc56909b7212426dcdfb09b7384c26dc4d509b70b9c26dc55d09b7186c26dcc3509b73024417408f811e29fa13cc7bd04f329ec13cc42304f32a4413cc52304f32a6c13cc8a504f3292c13cc7a904f329fc13cc78904f10aae04d82ab8266108213cca8104f3108c13cca8304f3097413cc4e904f3136c13cc7af04f31ee413cca8504f30a4413cc1e904f30fd413cc4ad04f314a413cc3d104f3035413cc28904f309e416b408f811e0aaa083c1070e11178e060803a839b30240e642ab824a0aaa2e6c5e90b6917165f985c597ea17162f685f288ef23bc483402b950600ae131802b852200ae262802b898600ae015847783d211de3fe847788ca11de23b832089a7134c4ef458b824a162e0f8822a8b0b225c02d456d8f5e2a12000c58b000300042b6c72d1c551476547851d9c6a22ca257c4970b71128617f882088fb22ac11f41a3950a068e06081a383460a32213c1371215108e54387b887e32a441f8c86307e325242894325845a2a3a168ca9105a30ee41f04235858a08d617482359c2208d671482359c4608d63e182358b0a0606422818190a61e6208cc6c9039101ce5418073904201ce2358073849e01ce03984ae81c335dc070c01301c3005c070c4d101c3212c070cd4501c31594070c55d01c32a14070c64d01c318b4070c3a101c30b34070c1cb01c33274070ccbd01c33354070c4cd01c32134070cd4101c3155c070c56301c315ac070c84701c3186c070ce3501c332dc070ccd101c3131c070c85701c334f4070c55301c31584070c56901c32124070cdfb01c3384c070c58b01c32a3c070c54901c320bc070c55f01c31e14070c1f901c30cb4070ce2b0941016e46386ca808b1c4c42d40279522009e02d80278e42009e11a80279506009e1f880278a3a009e54880278a4e009e57080278a4a009e013804594f601163de80459502011602d8045813e011602280e181c2046608c81818b9a060658281818b8e06062eb818186be06061cc8181912a060606d8181894e06061928181912606064f8818188a6060631d81818bfa2a1208cc05b023329ec08cc7bd02332a0408cc3f10233009c08cc51d0233149408ccae10233149c08cca91023308d408cca830233011408cc0e10233027c08cca79023304ec08cc581023308ac08cc3990233124c08cc491023307bc08cc48f0233036c08cca8d0233060408cc11905a3293c168c3190845060644a81819506060654881818f7a06065408181886e06062f181818d0606061ae818189e606060ac81818e1a060654781818cd618d2070c7bd01c32a04070c37501c30474070c1f501c319b4070c58101c329e4070cb0501c3171c070c6e701c30d7c070ca1901c3262c20f4045846a011630e804587e2011628e80458a4e011657080458a4a0116013804594f6011602d80458e8e01161df80458302011644a8045808a038658280e18b8e03862eb80e1860a2a0a022c05b008b009c022c3f1008b1474022c527008b1494022c235008b2a0c022c3bf008b29ec022cae1008b1874022c747008b0604022c0db008b0c64022c7af008b2a14022ca8d008b2a44022c7bd008b2a04022c09f008b29e4022c04501c3226c070c11901c31f5c070c2d101c31204070c49301c31244070c42301c308ac070c64301c304cc070c0e10dcd108e53c84239506108e54884238f7a108e5408423841a108e2118427884e11f6373847d8eea2a3a18cca91063319ac18cc34d0633197418cc9430dc50b4654182d195220b463de82d195020b4604f82d18cda0b4619a82d18eca0b4637382d183de0b462fd82d18bc60b4648582d18d5a0b4652b8446808b0fc4022c51d008b2b84022ca7b008b1ef4022ca81008b027c022c027008b016c022c527008b1494022c61d008b08d4022c747008b) (q (ReplayFast.packedGroup 6 0x3514147c555051f35dc147c563051f15ac147c847051f2a14147c64d051f18b4147c3a1051f0b34147c1cb051f031c147c217051f08bc147ccbd051f3354147c4cd051f2134147cd41051f153c147c561051f15a4147c849051f37ec147ce13051f004c147c2e7051f002c147ca81051f32bc147c455051f32dc147c6db051f022c45d41bb802e06ee26881bb909606ee6a281bb8aaa06ee6bb81bb8ac606ee2b581bb908e06ee54281bb8c9a06ee31681bb874206ee16681bb839606ee23c81bb981206ee06381bb842e06ee11781bb997a06ee66a81bb899a06ee42681bb9a8206ee2a781bb8ac206ee2b481bb909206ee6fd81bb9c2606ee00981bb85ce06ee00581bb8c3606ee2da81bb8b7606ee3be81bb8aea06ee64a81bb995e20ba067cd35019f1964067c017019f1344067c84b019f3514067c555019f35dc067c563019f15ac067c847019f2a14067c64d019f18b4067c3a1019f0b34067c1cb019f11e4067cc09019f031c067c217019f08bc067ccbd019f3354067c4cd019f2134067cd41019f153c067c561019f15a4067c849019f37ec067ce13019f3bf4067ca91019f10dc067c1c5019f054c067c575019f32bc067ccb7019f3344067c4c7019f215c067cd3d019f1524067c55f019f07e4067c855019f37dc067ce0f019f38b4067c307019f210c067c31b019f3874067c1bb019f0724067c5fb019f1d0c067c533019f167c067c5c3019f3bcc067c0cf051f267c05f41399d5604e6756813991ca1fea05fc5cd017f115c54f40b594f602d606e80b5953602d645280b5952202d64e180b5804e02d609c80b5816a02fe3fd80bf8b6a02fe45f80bf8f0602fe48280bf936217aa05aca91016b29ec05ac8a5016b02d405fc9b1017f291c48240b5884602d654880b594f602d645280b58e4602d64e280b5950202d612b80b595c602d626b80b585ae02d645880b58e4202d653f80b586ea02d605a80bf950a1eba05aca81016b095c05ac765016b29e405ac1e9016b087405ac4ad016b11c405ac0d5016b038c05ac0e5016b132405ac28f016b02d405fc0bf068702041a1c34106870d0c1e6ca8d079b1ffc1e6c7170b5d04e6211813984f204e64e28139950204e612b813994f604e606e8139953604e64528139952204e64bf81399d7604e677e81399e5e04e678e8139873604e624681398b2604e657181399a6a04e64e08139938604e61ba813999c204e61e6813988f204e60db81398cb204e63d78139950a04e66bb81398c9a04e60f48139843a04e610c81398a5204e609c8473956611ce6048473914611ce53c8473905611ce0638473821611ce1668473824a11ce09a84738d4a11ce2cf84738f7e11ce3dc8473986a11ce6d78473842e11ce23984a192a212864a784a18eae128654684a19c06128641084a185fe0bca239ca7b08e711e4239ca8508e72a04239cc0908e720ac239c2cd08e707a4239c13908e7108c239ca9108e7042c239cd7708e7095c239c8a508e73aec239cae308e734d4239cce108e7009c239c67908e7144c239c78308e7218c239c15308e72a34239ce0308e715d425043cd88460f364e283cd95020f3612b83cd94f60f3606e83cd95360f3654883cd95c60f361ba83cd8f5e0f3654283cd83d20f3610e83cd84320f3609c83cd95660f3653c83cd82160f3623883cd811a0f3626483cd90420f3614583cd88e60f3632083cd8172145206eca7b01bb229406ec3cd01bb2a0c06ec23d01bb037427eca9109fb2a0c27eca7b09fb270c27ec9b109fb13f42fec4370bfb23842fec8bf121d13f601385b4879b2a441e6ca7b079b09e41e6c9c3079b27141e6c423079b2a041e6c257079b0dd41e6c7af079b2a141e6c1e9079b14a41e6c5b1079b30241e6c82b079b0b341e6c1cb079b19341e6c0c7079b08641e6c21d079b0a441e6c0dd079b135c1e6cd77079b34d41e6c013079b27041e6cf2f079b3c741e6cce1079b1c841e6c723079b29fc1e6ccaf079b36bc1e6c2d7079b194c1e6c125079b04d41e6ccbb079b039c1e6c0d5079b32741e6c347079b21441e6ccd5079b30d41e6c3d1079b32dc1e6c4d1079b13341e6c217079b13f41e6ccd1079b212c1e6c84d079b12fc1e6c4c7079b35141e6cd41079b14f41e6c857079b15941e6c557079b09dc1e6cd3d079b15741e6c563079b150c1e6c553079b15ac1e6c2e3079b157c1e6c847079b15a41e6c1f9079b21241e6c855079b37ec1e6c571079b291c1e640dd94f6037645280dc8bf711e42fdca850bf719342fdcd770bf734d42fdc6650bf71e3c2fdc7650bf717b42fdccaf0be715d430944a185e612863ab84a08bdb005c2f6c4d10bdb212c2f6cd450bdb15542f6c5630bdb15ac2f6c8470bdb18b42f6c3a10bdb0b342f6c1cb0bdb32ec2f6ccd50bdb13342f6c84d0bdb35042f6c54f0bdb15842f6c5690bdb21242f6cdfb0bdb384c2f6c0c70bdb085c2f6c22f0bdb32dc2f6ccd10bdb131c2f6c8570bdb34f42f6c5490bdb157c2f6c1f90bdb21542f6cdf70bdb383c2f6ce2d0bdb0c1c2f6c0130bdb156c2f6c00b0bdb186c2f6c0010bdb14dc2f6c68f0605148e2cb8708822b0d5c08ac597022b1c2408ac7f3022b20dc2ee40df9222037e4d3841e81bb037406fca8301bf270c06fc02701bf291c06fc66301bf04543fd40dd9522037652380dd94f6) (ReplayFast.packedGroup 6 0x13fc121415d82ba0d9e0ab8367950a0d9e0f483679d760d9e77e836795c60d9e080836782060d9e01e836786620d9e2cf83679de60d9e222836789f20d9e06083d0807b3aac01ecead007b13ec01ec3c900790aa653d82a982a20aa645282a984f20aa654882a992fe0aa605a82a9804e0aa63d782a9912a0aa63d482a9950a0aa653f82a986ce0aa625082a994aa0aa63eb82a9918e0aa615485b489431ef45404473826611ce4208473995e11ce65d847399aa11ce2668473909a11ce6a084738c5a11ce1d08473859a11ce64e8473996e11ce6688473898e11ce42b84739a7a11ce2a984738ac211ce2b48473909211ce0638473842e11ce1cf84738abe11ce0fc847390aa11ce6fb84739c0611ce00b847389a211ce42584739a8a11ce2ab84738ac611ce2b58473908e11ce6fd84739c2611ce00984738aca11ce00584738c3611ce43e84738eae11ce15e847388ca11ce1d18473801211ce29b81c88447004c111c55b04471574111cce104472104111ccbb04472144111c4d10447212c111cd4504471554111c563044715ac111c847044718b4111c3a104470b34111cc9d044732dc111ccd704471334111c84d04473504111c54f04471584111c56904472124111cdfb044715c4111c65904471b8c111ccd1044714dc111c4c704470734111c8570447085c111cd3d044712fc111c54904450546211815182a211ce12b84f086870ff43fb415194f605464528151816a054654d81518b9e05461fd815186ce05460d881518846054613c81518f7605463d78151950a05463df8151986a054644a81518d7e05463c481519a9e054679781519e3a05461cd81519522054641981518f5205461e28151928e054653f8151995e054654681519c06054632c81518ca605463de81519502054669a815183d20546122815182a20d0e3dc83439b5e0d0e604834288e30ff422ac7f7038d0d0e75d83438d860d0e670834381ba0d0e1478343836e0d0e1fc8343918a0d0e52887d686370f7c3eb428f9aee0a3e542828f8c9a0a3e316828f87420a3e166828f83960a3e65d828f90a20a3e268828f90960a3e6a2828f8aaa0a3e2b1828f8ad60a3e423828f993a0a3e65b828f99ae0a3e266828f909a0a3e6a0828f8a9e0a3e2b0828f8ad20a3e424828f9bf60a3e709828f80260a3e2ad828f8aba0a3e2b8828f905e0a3e070828f83c206de5f981b797ea06de43581b78bce071206ecd7701bb004c06ec55b01bb157406ecce101bb2a1406ec64d01bb18b406ec3a101bb0b3406ec1cb01bb32ec06ec85101bb134406ec84b01bb351406ec55501bb158c06ec56b01bb211c06ecc9d01bb32dc06eccd701bb133406ec84d01bb350406ec54f01bb158406ec56901bb212406ecdfb01bb15c406ece1301bb000406ecebb01bb22f406ec82f01bb001c32c40b584f202d679780b59e3a02d653d80b5884602d667080b5873602d601380b586ea02d64e280b5938602d606e80b5891a02d62c980b5952202d677e80b59d7602d645280b5816a06de54181b79a9a06de23c81b7836e0a3e390828f8e460a3e53f828f9b5e0a3e26c828f8eca0a3e604828f94f20a3e458828f8b6a0a3e3fd828f8b760a3e547828f9c6a0a3e2f2828f8f5e0a3e3df828f948e0a3e374828f800a0a3e2bb828f904a0a3e61a828f920a0a3e664828f951a0a3e701828f93560a3e14785ca836f29ec0dbc0b5036f2a0c0dbc423036f03740dbca9b036f22940dbc279036f2a440dbc97f036f3cbc0dbcf1d036f0e6c0dbc48d036f164c0dbc9c5036f2a040dbc027036f06dc18dc31b068713641a1c449068719e41a1c22d06872a3c1a1c77906871df42da431b9a9a0c6e541831b86860c6e4e2831b86ea0c6e548831b92a20c6e53f831b929e0c6e701831b951a0c6e657831b9a9a0c6e69a831b99c20c6e4e0831b8cb20c6e00b831b89a20c6e425831b9a8a0c6e2aa831b8f5e0c6e6bb831b8ac60c6e542831b8c9a0c6e53d831b95060c6e23c831b914a0c6e75d831b9dfa0c6e4e1831b804e0c6e604831b90560c6e063831b859a0c6e0e5831b99760c6e66a831b899a0c6e426831b9a820c6e2a7831b8ac20c6e0ff831b908e0c6e3df831b8f720c6e523831b986a0c6e6d7831b842e0c6e2b4831b845e0c6e424831b996e0c6e6fd831b99a20c6e709831b898e0c6e42b831b9a7a0c6e2a4831b8abe0c6e0fc831b90aa0c6e6fb831b9c1e0c6e716831b860e0c6e421831b88aa0c6e42f831b934e0c6e09c831b951e0c6e71a831b9dea0c6e18d84718b3e115e196828e88ab29ec22ac8a512090d0e4e2834388460d0e540834395360d0e53d8343914a0d0e01383438cf20d0e1168343951e0d0e1a184558ef211563be85b48687108c1a1ca9b06872a441a1c97f0687144c1a1c22d068738d41a1ca8f068729ec1a1c679068727ac1a1c8a50687111c1a1c9c5068727041a1c7af06873aec1a1c9c306870dd41a1c02706871efc1a1c7b9068730d41a1cdaf019f2a04067ca91019f218c067ca8d019f0094067ce03019f2164067c865019f1964067c479019f3bf4067cce1019f3024067c139019f033c1a1c00506870d0c22ac28f08ab167c22acef308ab0e9c22ac99f08ab199422ac0bf079b0d5c29143438ef60d0e2ba834382a60d0e3be86c6851f34d4147c017051f1344147c84b051f)))) (q (q (ReplayFast.packedGroup 6 0x1b0c0b8c20f02e33bf40b8c39b02e316840b8cebb02e33cbc0b8c02702e330240b8c0c702e3085c0b8c22f02e332dc0b8ccd102e3131c0b8c85702e334f40b8c54902e3157c0b8c1f902e321540b8cdf702e3383c0b8ce2d02e30c1c0b8c84302e305840b8c8c702e30c4c0b8c7b102e307240b8c82f02e314dc0b8c59f02e307dc0b8c1d302e315040b8ce0d02e308240b8ce2902e31f0c0b8c2f10301058645281619536058644a87fa82bb108c0aec03d02bb1afc0aeca7b02bb22940aec0eb02bb1ebc0aeca8502bb12540aec48b02bb2b840aec02702bb12840aec7bd02bb1ee40aec1e902bb08740aec15d02c30b5c0b0c16f02c309540b0c5f70b690576013815d8846057601e815d8f5e0576542815d94f6057635f815d914a0576250815d892a05763de815d843a057609a815d95c205763b2815d94f20576256815d83d20576251815d858e057606a815d8b7605763fb875482532a0c094ca8502532a04094c21d025312b4094c1e902530494094c13502530354094c32108a903ae21180eb807a03ae54180eb8d7e03ae3d780eb950a03ae53d80eb914a03ae24a80eb891603ae57080eb804e03ae25080eb83d203ae12780eb864203ae3de80eb8a5203ae41080eb80c6194205ac0b501d700f4075c42301d7270c075ca7b01d72294075c52501d72a6c075c02701d716d4075c5e501d7291c33140b5807a02d650380b5884602d64e280b5892a02d625280b5891602d625180b5877e02d657080b5950602d605a80eb81d604a614881298f5e2a12075c42301d700f4075ca9101d71c8c075c4d701d72a0c075cae101d72714075c49501d72a04075c76501d729e4075ca7b01d72294075c4a301d7009c075c2d701d716ec075c6b501d7195c075c13501d70fdc075c7af01d72a14075c1e901d712b4075c0d50fed02d654180b5950202d654880b58a2602d63d780b58e2e02d643180b5950a02d614880b583d202d610e80b5849e02d619080b5848a02d641080b582e21d7a01eca91007b00f405ac7bd150100f601e80b5950602d605a80eb87ba03ae3dc80eb884603ae53d80eb816a03ae01e80eb950603ae3c480eb953603ae57180eb9b5e03ae13c80eb8a7e03ae45280eb87ae03ae4a380eb8f7a03ae3d780eb9e5e03ae78e80eb873603ae24680eb8b2603ae4a880eb888203ae3df80eb9c0603ae6a680eb81d604a63eb8129897204a641681299a6a04a665781298cb204a661a8129981204a66bb812999c204a600b812989a204a64258129950a04a632681298c5a04a61d08129859a04a60e58129997604a666a8129899a04a642681299a8e04a62aa81298ac604a62b58129908e04a66a081298a9e04a62b081298ad204a642481299bf604a6709812989aa04a62ad8129801604a630d81299d7604a677e812994f604a623c8129804e04a62da8129920a04a63be81298bca04a64d38129992a04a61be88a681d729ec075c03d01d72a0c075c8a501d722fc075c8c701d7009c3fd403d807a03ae3de8a80807b00f4075c0eb025329fc094c721152103ae05a80eb952203ae1b280eb836203ae1eb80eb928e03ae21180eb816a03ae53d80eb807a03ae35f80eb84ae03ae26b80eb804e03ae39080eb86ca03ae2da80eb825203ae2dd80eb87ae03ae1b880eb8f0603ae02380eb85fa03ae4d880eb86a203ae1d280eb831a03ae48280eb82be03ae0b080eb828a03ae23280eb86fe03ae00480eb8bce03ae07480eb81d605760e4815d849e05762ed815d83d20da20abc09b02af04cc21041519d560546756815191e605464768a9e807b00f40a8c7bd150100f63de803d84f200f605a803d82a200f6548803d94f600f6452803d836200f61e2803d951a00f61eb803d928e00f64a8803d8f7200f653f803d804e00f61b8803d8f7e00f661a803d9e5e00f678e803d873600f6154803d891a00f62c9803d87f600f6701803d8cb200f6657803d8f5e00f601e81578f0616d201ecd77007b338401ec653007b210401eccbb007b335401ec4cd007b213401eca85007b193401ec62d007b0e8401ec2cd007b327401eccb7007b334401ec4c7007b215c01ecd43007b34d401ecd3d007b154c01ec561007b36bc01ec569007b212401ec017007b134401ec84b007b351c01ec4d5007b159401ec557007b158c01ec00b007b07fc01ec847007b186c01ec1e9007b108c01ec25d007b29ec01ec8a5007b2a4401ecae3007b353c01ec245007b00f40abc54902af22c40abc86902b900f6211803d95c600f612e803d950a00f60f4803d848a00f60ab803d9a9e00f669a803d8ca600f653d803d914a00f675d803d9dfa00f6670803d804e00f616b803d981200f60eb803d82de00f601e836788420d9e04d836781420d9e53c836787920d9e2cf83679dea0d9e779836789f20d9a1e4cd770793005c1e4c4d10793212c1e4c841079332ec1e4ccd5079313341e4c84d0793351c1e4ca85079319341e4c62d07930e841e4c2cd079332741e4ccb7079333441e4c4c70793215c1e4cd430793155c1e4c563079334f41e4c553079315841e4c1ff0793211c1e4c5490793157c1e4c1fb079321241e4cdfb0793384c1e4c4d5079315941e4c00b0793186c1e4c82f079303841e4c36d0b610d9e22183678bc60f4201eca85007b07a401ecae3007b3aac01ec03d06cf) (ReplayFast.packedGroup 6 0x97413ccd4d04f3074c13cccc904f3331c13cc6df04f32a7c13cc5ef04f3159c2dc425d950a0976540825d952e07ee0f481fb8fe220820c0c423030300f40c0ca9703032b840c0c52703032c8c0c0c37503031d940c0ca7903031ee40c0cdaf03031efc0c0cc3503031ebc0c0cd7703032a140c0ca37030303ac0c0c3bf030320740c0c52503032a6c0c0c6c303030e6c0c0cf1f03033cbc0c0c83303032a440c0cebb030329ec0c0cce10303009c0c0c65903030f340c0c18103f7218c0fdc86503f721640fdc85f03f72a340fdce0303f72a3c0fdce3503f706340fdc44703f7107c0fdc90103f723bc0fdc15303f735340fdc1f703f7074c0fdc6b90b75074e70181d38f72074e3d781d39646074e3df81d394f6074e07581d388f2074e65781d283ef32540fbcc9303ef1a6424f41d399c2074e21181d3807a074e54b81d38a4a074e54d81d38d86074e1cd81d39e3e074e29381d39e5e074e41981d39d76136a0d8cd350363004c0d8c017036313440d8c84b036335140d8c565036315740d8c5550363158c0d8c56b0363211c0d8c61b036318b40d8c3a103630b340d8c1cb03632a040d8c76503631a3c0d8c537036332740d8c1cd036332f40d8c217036333540d8c4bf036313340d8ccb9036321340d8ccd1036335040d8c4c70363153c0d8c857036315840d8cd3d036315a40d8c549036321240d8c55f036337ec0d8c1f90363384c0d8c855036300040d8cdf7036312ec0d8ce0f03631b4c0d8c32d036338b40d8c7c503631b6c38241538ca6054a0c6cd35031b004c0c6cce1031b19640c6c017031b13440c6c84b031b35140c6c565031b15740c6c64d031b18b40c6c3a1031b0b340c6c1cb031b1d940c6ca79031b2a440c6c9a7031b262c0c6c3b9031b1ec40c6c537031b32740c6c1cd031b32f40c6c217031b33540c6c4bf031b13340c6ccb9031b21340c6cd41031b155c0c6c563031b15ac0c6c847031b17cc0c6ccaf031b0bcc0c6c83b031b088c0c6c2ff031b0cb40c6c7fd1a9906062118181807a060654b81818a4e06063dc81819b5e06063d781819aee060659181819a6a0606009818199c2060632c8181802e06062688181909606066a281818aca06062ae8181877e0606570818186ea06063b281818f7e060661a8181950a060632681818c5a06061d08181859a06060e58181948e060653d818181d6060623c8181903a060629281819536060636181818736060678f81819e5e060641981819522060675d8181804e060620e81818a2606064c58181877206063d881818a6e060664e8181839a060665e8181842e060666a8181897e0606266818199720606426818199a206066a08181898e06062ab818190ae06062b181819a7a06062b581818aa6060642381818ac206062b48181909206066fd81818ae2060646481819c060606709818182a606066a681818a9206062af817183f205c642a81719bee05c643e8171857a05c614e817184ee05c6604838282a72a340a9ca8502a719340a9cd7702a734d40a9ca8102a711e40a9ca9702a70a440a9c21d02a707a40a9c7f102a730240a9c82102a711cc0a9c46902a712140a9c15f02a71ae40a9c8a902a709540a9c5f702a5057641683ac81d71ef407540fd950603f61fb80fd8e92071a075cd4f01d7108c075c03d01d72a5c075c52501d72a6c075c7af01d735dc075cce101d72a0c075c65301d72104075c52701d70efc075c7bf01d730d4075ca8501d71934075c62d01d70e84075c2cd01d73274075ccbd01d72144075c4d101d7212c075c4d501d7156c075c6bf01d72074075c6c301d70e6c075cf1f01d73cbc075c83301d73aec075cae101d72a04075cd3501d701cc075c1e901d73514075c48101d7114c075c45101d71554075c24301d7093c075c56301d70fdc075c00b01d71e9c075c7f701d73354075c0c301d70ff4075c4cd01d71e14075c07d01d72134075cc0901d7379c075cd4101d7031c075c54f01d7085c075c56101d70d24075c4bf01d707fc075ccd101d7211c075c4c701d737e4075c85701d715c4075cd3d01d71524075c55f01d707ec075c84901d737d4075ce1501d70004075c7b901d736bc075c1f901d72154075c87d01d737c4075c2bd01d73844075c29d01d738b4075c7c501d709dc075ce0b01d714f4075ce0301d71d1c65740b581420de2039ca8100e72a0c039ca9700e72a14039c1e900e701cc05ac469064100f653d803d884600f601e80b58a4a02d61df80b5894602d625280b5953602d654880b5816a03ae53f80eb8e8e03ae39080eb92a203ae07e80eb951a03ae3c780eb8a2603ae2df80eb94f203ae0248232816b1ee405ac7bd016b36bc05ac423016b00f405aca91016b29ec05ac8a5016b03ac05ac0b502bb14940aeca9b02bb27940aeca1702bb253c0aece0302bb1ebc0aecd7702bb33840aec63d02bb251c0aec65902bb005c0aec4d102bb212c0aec52702bb0efc0aec7bf02bb30d40aeca8502bb19340aec62d02bb0e840aec2cd02bb072c0aec95102bb32bc0aeccbb02bb33540aec4cd02bb21340aecd4702bb05740b8cd4d02e315540b8c56302e315ac0b8c84702e334d40b8cd4102e3153c0b8c56102e315a40b8c84902e337ec0b8ce1302e32b840b8c49502e31d940b8c4d502e315940b8c00b02e3186c0b8c47902e3)) (q (ReplayFast.packedGroup 6 0x75661a81d58a4a075654d81d58f5e075654281d59aee075657081d58eca07560ea81fb9c0607ee54681fb9a6a07ee00981fb8c9a07ee31681fb874207ee16681fb839607ee53d81fb88f207ee40e81fb873607ee78f81fb9e5e07ee41981fb99c207ee0bb81fb82ea07ee0f281fb8dc607ee38681fb8f6207ee0da81fb995e07ee64e81fb9bd207ee65d81fb996e07ee42881fb99ae07ee26881fb899a07ee42581fb909a07ee6a281fb9a8207ee2b281fb8aae07ee2ae81fb8ac607ee30b81fb8ad607ee42381fb9bf207ee70981fb800207ee0d881fb9a9a07ee2a781fb981207ee45681fc83632a040d8ca8503632a5c0d8c29103f5054e2118153807a054e54b81538a4e054e3dc81539b5e054e548815382e2054e42f81539c6a054e547815381d6054e1df81538302054e3df8153986a054e29281539536054e3d78153950a054e6bb815395c2054e3b2815383aa054e7018153951a054e3268153903a054e36181538736054e78f81539e5e054e41981539d76054e53d815399c2054e01381538cb2054e0c68153888e054e0a981b19a9a06c60d8827983920976189825d94321c020b8c0eb02e3108c0b8c03d02e32a5c0b8c52702e30efc0b8c7bf02e330d40b8c52502e32a6c0b8c7af02e32a140b8cd7702e32b840b8c76502e307540b8ce0302e334d40b8c01302e319340b8c62d02e30e840b8c2cd02e3072c0b8ca7b02e311e40b8c81d02e31b0c0b8c39b02e33c7c0b8cf2f02e320cc0b8ca9102e33aec0b8cce102e3009c0b8c41d02e3144c0b8c99302e3262c0b8c3b902e319640b8c7b102e314dc0b8c01702e332740b8c1cd02e313440b8ccbd02e3085c0b8c84b02e333540b8c4bf02e335140b8c4cd02e332e40b8c56502e321340b8ccd102e335040b8c4c702e3155c0b8c85702e3158c0b8cd3d02e3002c0b8c55302e315840b8c1ff02e3211c0b8c61b02e31ee40b8cdaf02e3054c0b8c56902e335340b8c84902e315240b8cdfb02e3157c0b8ce1302e1075669a81d58026075632681d58c5a07561d081d5859a07560e581d594f6075623c81d58846075601e81d5952e075629281d59536075636181d58736075678f81d58a4e075679781d59066075675d81d5877e075667081d58e8e075616881d5995e07560bb81d58d1e075629b81d58f72075665d81d58cb2075664e81d5839a07566d781d590a2075666a81d5996e075610b81d589a2075626681d599a2075625f81d59096075642681d5898e075629e81d59a8a07566a081d590ae075613b81d58aca07562ab81d59a7a07562a181d58aba07562b181d58aa6075617181d58abe07562b581d58ad207560fc81d5908e075642481d590aa07566fd81d58cfe07566fb81d58ae2075643e81d5857a075660483a2830303ac0c0c423030300f40c0ca9703032a440c0c52503032a6c0c0c3bf03032b840c0ca7b0303009c0c0c37503032c8c0c0c765030329e40c0c18103ab06bc0eac1ab03ab06140eac44703ab144c0eac86503ab075412ec57504bb1b1c12ec45d04bb1a2412ec59704bb16a412ec5e907b1075621181d5807a075654b81d58a4e07563dc81d59b5e07563d781d59aee075659181d59a6a075600981d5804e075653d81d595c207561df81d58a4a075654d81d59522075640e81d586ea07560c081d5835e07560d581d5830a075622381d5845a07561f881d5951a075628981d58e2e075643281d5837607566a681d58ab607562ae81d59c6a075654781d59c06075600381d58f7e075661a81d5950a075632681d58c5a07561d081d5859a07560e581d581d6075623c81d58d8607561cd81d59e3e075679781d59066075675d81d599c2075665781d59976075642881d589a2075642581d59a8a07562aa81d58ac607562b581d5908e075630d81d59812075606381d5842e075611781d5996e075666b81d5899a075642681d59a8207562a781d58ac207562b481d5909207566fd81d59c26075600081d59176074e66481d3998e074e3d381d38342074e0e381d38d66074e32588b683772a3c0ddc99b03771d940ddca7903772a140ddca8103772a5c0ddc291037712b40ddc1e903771fc40ddc25d0377025c0ddc0a1037718240ddc28903770eb40ddc469037712140ddc15f03771fd40ddc085037710040ddc30903770d140ddc06b037701940ddc06103771c240ddc45d03771b7c0ddc19d0377159c0ddc301037707542d441818846060601e8181952e060657081818a4e0606591818186ea06063b2818194f206063dc81819b5e06063df8181986a06063d78181950a060669a8181946e060607581818a4a060654d81818d8606061cd81819e3e060679781819066060654881819d7606061df818194f606066708181804e060613c81818cb206060c081bb828a06ee33281bb8a1a06ee3bd81bb8c2a06ee16881bb883a06ee20f81bb9a9a06ee70181bb920206ee0e981bb8b6a06ee0dd82a9992a0aa63b8843e84f3108c13cc03d04f32a5c13ccae104f32c8c13cc37504f31d9413cca7904f328dc13cc7af04f303ac13cc3bf04f3207413cca9104f3149413cca9b04f329ec13cc02704f305dc13cc17504f3079413cc99304f30b4413cc6e304f31ec413cc70d04f31c9c13cc41d04f3107c13cca8d04f30a8413cc7df04f31f8413cc86504f3216413cc90104f3) (q (ReplayFast.packedGroup 6 0x7ee1df81fb8f7e07ee61a81fb950a07ee32681fb8c5a07ee1d081fb859a07ee0e581fb81d607ee0a981fb88a207ee19381fb993a07ee65e81fb90a207ee26881fb909607ee6a281fb8aca07ee32c81fb99aa07ee26681fb909a07ee6a081fb8aae07ee2b181fb801607ee22981fb94f607ee23c81fb8d8607ee1cd81fb9e3e07ee79781fb906607ee75d81fb95c207ee14881fb82ae07ee18481fb888e07ee3dc81fb981207ee06381fb842e07ee1a481fb99a207ee26381fb90ae07ee69e81fb8aa607ee2b081fb83f60c866d7832183fe0c8642381ea83f70c9c0fdc7bf03f730d40fdc47903f72a440fdca9b03f7036c0fdc70d03f7076c0fdc53703f507ae54081eb950a07ae0f481eb9c0607ae54681eb9a6a07ae6bb81eb83aa07ae41d81eb85e607ae0f58321865a0c8617f84e486132a04184c423061300f4184ca9706131494184ca9b06131ebc184ca85061307a4184c29106131964184cd350613149c184c7bf061330d4184c64d061318b4184c3a106130b34184c6c306130e6c184cf1f06133cbc184c83306132a44184cebb061329ec184cce10613269c184c98b06130ee4184c5f30613076c184c53706131ee4184c1cd061336bc184c21703a909e60c08279884609e601e8279952e09e62928279953609e62938279877e09e613c82f1951e0bc646582a98e5e1f5a13cc17104f3380c13cc42304f300f413cca9704f3149413cca9b04f3060413cc7af04f335dc13ccd3504f3338413cc52704f30efc13cc7bf04f330d413cca8504f3193413cc62d04f30e8413cc2cd04f3072c13cc0eb04f32a0413cc15304f3114413cc32704f3327413cccbd04f3214413cc4d104f3212c13ccd4504f3196413cccd504f3133413cc84d04f3350413cc55704f3158c13cca7b04f32a4413cc41d04f31ee413ccdaf04f315ac13cc84704f309e4154cd4d0553153c154c561055315a4154c8490553004c154c5650553002c154c61b05530ee4154c1db05532a34154c47905530e6c154cf1f05533cbc154c83305533024154c0c70553085c154c4bf055332e4154ccd10553131c154c857055334f4154c5490553157c154c1f905532154154c32f055338d4154c8cb05531cbc3eb4279884609e601e8279952e09e6293827994f609e61df82798a4a09e654d8279952209e63d78279950a09e65408279883a09e628982798f7209e66d78279877209e60ed827982e209e632c82798f7e09e661a82798c9a09e63168279874209e6166827981d609e60a9827988a209e61938279993a09e622982799a6a09e66bb827988f209e63618279873609e678f82799e5e09e641982799d7609e66708279804e09e6148827983d209e60ab82798a6e09e60e68279842e09e61a4827999a209e6263827990ae09e669e827983aa09e635c8279820e09e671a8279951e07ee3dc81fb9b5e07ee69a81fb8c5a07ee1d081fb859a07ee0e581fb993a07ee65e81fb99aa07ee26681fb909a07ee6a081fb8aa607ee2b081fb8ad207ee42481fb802607ee42881fb89a207ee42581fb9a8a07ee2b281fb8aae07ee2b181fb801607ee70181fb8ad607ee42381fb8c3607ee54681fb865e07ee42a81fb83f207ee2af81fb8a8607ee13b81fb98120e0a083ca79020f137c083c5a5020d075670181d5951a07566bb81d5950a07563ab81d585e607560e381d585fe0d0a0b8c42302e300f40b8ca9702e314940b8ca9b02e31ebc0b8cd7702e334d40b8c01302e333840b8c52702e31efc0b8cc3502e32a140b8c64d02e318b40b8c3a102e30b340b8c1cb02e303ac0b8ca8102e3054c0b8c45102e30c9c0b8cc9d02e332f40b8c85102e313440b8c84b02e335140b8c56502e319640b8ccd502e313340b8c84d02e335040b8c55702e3158c0b8c00b02e329ec0b8c47902e31b0c0b8c39b02e33c7c0b8cf2f02e320cc0b8cebb02e31d1c0b8ccaf02e332dc0b8ccd102e31ee40b8c4c702e336bc0b8c85702e315ac0b8cd3d02e3211c0b8c55302e315840b8c56902e321240b8cdfb02e319fc0b8c57102e305c40eacd4d03ab15240eac55f03ab07e40eac85503ab37dc0eac87d03ab0af40eac29d03ab09dc0eac53d03ab12fc0eac21703ab30240634171884605c601e8171952e05c62928171953605c63d781719aee05c669a8171802605c667081718a4e05c61df81718f7e05c661a8171950a05c632681718c5a05c61d08171859a05c60e5817181d605c6540817182a605c62288171864e05c664e8171997a05c6428817189a205c642581719a8a05c62b281718cb205c666a8171899a05c642681719a8205c62ab81718ac605c6005817194f605c63dc81719b5e05c62b58171908e05c63a38171995e05c665b817199a205c6263817190ae05c669e81718aa605c62b081718ad205c642481719bf605c62b881718cfe05c6168817188f205c63618171873605c678f81719e5e05c641981719d7605c60ab81718a6e05c60e68171842e05c61cf81718abe05c60fc817190aa05c66fb817190fa05c615e817198120e8a0a9c42302a700f40a9ca9702a714940a9ca9b02a706040a9c0eb02a72a440a9c52702a72b840a9c76502a729e40a9c17102a707540a9c15303f714340fdc25d0fe5075621181d5807a075654b81d58a4e07563dc81d59b5e075654881d581d607561df81d58f7e) (ReplayFast.packedGroup 6 0xf40b8ca9702e3149c0b8c52502e32a6c0b8c0eb02e31ee40b8cdaf02e306040b8c7af02e335dc0b8cd3502e3004c0b8cce102e30efc0b8c7bf02e330d40b8ca8502e319340b8c62d02e30e840b8c2cd02e3072c0b8c00b02e305cc0b8c4f302e332bc0b8ccbb02e321440b8c4d102e3212c0b8cd4502e315940b8c55d02e30fc40b8ce0302e311e40b8cae102e320740b8ca8102e32a340b8c2a902e330240b8c0c702e3085c0b8c22f02e332dc0b8ccd702e313340b8c84d02e335040b8c55702e3158c0b8c56b02e3211c0b8c61b02e300940b8c8cb02e338d40b8c51302e3067c0b8ca9102e310740b8c99b02e3001c0b8c6c302e30e6c0b8cf1f02e33cbc0b8c83302e33aec0b8c02702e31d940b8c15302e333240b8ccc702e31e9c0b8c1a102e31acc0b8c1c702e312fc0b8c64b02e3140c0b8cdf902e3131c0b8ce1302e3215c0b8c00102e334f40b8c55302e307f40b8cd4d02e30fdc0b8c46902e312140b8c40102e30c2c0b8c6ed02e306ec0b8c56f08b9054e6bb81539a6a054e3df8153986a054e54281538c9a054e31681538742054e16681538396054e65781539976054e428815389a2054e42581539a8a054e0638153842e054e1178153996e054e66b8153899a054e42681539a82054e2ab81538ac6054e2b58153908e054e00981538aca054e2ae81539c06054e546815382a605c641d81719a9a115a0a9cd7702a734d40a9c7bf02a730d40a9ca8502a719340a9c62d02a70e840a9c2cd02a7072c0a9ccaf02a732ec0a9c85102a713440a9c84b02a735140a9ccd502a713340a9c84d02a735040a9c55702a7158c0a9c56b02a7211c0a9c01302a715940a9c55d02a7380c0a9ca8d02a72a040a9ca9702a720740a9c65302a70a440a9c1e902a732740a9ccb702a703fc0a9c45302a730240a9c0c702a7085c0a9c1d502a70bcc0a9c1eb02a70bfc0a9ce3502a721ec0a9c8cb063503fe54680ff9a6a03fe54280ff8c9a03fe31680ff874203fe16680ff9aee03fe0d880ff981203fe4368756801734d4005ca81001729ec005c423001700f4005ca970017149c005c52500172a6c005c0eb00171ee4005cdaf00170efc005c18100171efc005cc3500171ebc005ca8500171934005c62d00170e84005c2cd001735dc005c47900172074005c6c300170e6c005cf1f00173cbc005c83300172a44005cebb00173384005c1530017124c005c45100171f04005c00b01ff03fc0b8ca8d02e3380c0b8c17102ef22640bbca7902ef19940bbc50d02ef19a40bbc6e302ef05dc0e6c1c9039b06d40e6cde9039b0bcc0e6c217039b30240634177953609720b8ca9102e310740b8c50d02e3009417840ff801603fe21180ff807a03fe54b80ff8a4e03fe29280ff953603fe07580ff8f7203fe6d780ff8f5e03fe6bb80ff9a6a03fe67080ff877e03fe3df80ff986a03fe54280ff8c9a03fe31680ff874203fe16680ff839603fe54080ff82a603fe22880ff864e03fe64e80ff997a03fe42880ff89a203fe42580ff9a8a03fe3e080ff99aa03fe26680ff909a03fe6a080ff8aae03fe2b180ff8ad603fe42380ff802603fe2b280ff8aba03fe36180ff873603fe78f80ff9e5e03fe41980ff9d7603fe3a380ff85a203fe65780ff8cca03fe07f8171996e05c653c81718b2a05c6668817182ae05c60e68171898e05c66a68171842e05c642b81718a9e05c625f81719a7a05c62b081718a7a05c62a481718ad205c613b81718abe05c64248171853a05c60fc81719bf605c633f8171857a05c642a81718ae2220a005c423001700f4005ca9700171494005ca9b00171ebc005ca8500172a04005c15300171144005c7c1001734d4005ca7b0017149c005c0eb00171ee4005cdaf00170efc005c7bf001730d4005c64d001718b4005c3a100170b34005cd77001711e4005c6c300170e6c005cf1f00173cbc005c83300172a44005cebb00173384005c00b02e305dc0b8c17502e30b440b8c6e302e31c340b8ce0302e306d40b8cde902e321bc179400b81d6002e01e800b952e002e540800b82a6002e228800b864e002e249800b9a6a002e53d800b8846002e293800b8a4a002e3dc800b9b5e002e0c0800b8f5e002e1df800b903a002e1cd800b9e3e002e797800b9066002e548800b82e2002e13c800b83f6002e546800b9c06002e44c800b9a9a002e53c800b9812002e670800b8cb2002e3df800b986a002e542800b8c9a002e316800b8742002e166800b993a002e23c800b818e002e10b800b897e002e65c800b99a2002e263800b90ae002e6bb800b8026002e0e5800b997a002e428800b89a2002e425800b9a8a002e2b2800b99aa002e266800b909a002e6a0800b8aae002e2b1800b8016076e2a781db8ac2076e0ff81db908e076e30d81db9522076e42f81db9c6a076e54781db9536076e36181db9d76076e2b481db9092076e6fd81db9c26076e11181db888e076e41781db995e076e06d81db8e1a076e0ed83098a6e0c26197830987060c2642a830984ee0c260fc83099a7e0c262a1855e84472a44111c9a70447262c111c5f3044732bc11141fb950207ee0b881fb951a07ee21181fb807a07ee54b81fb952207ee13c81fb90be07ee54781fb804a07ee71a81fb8a4a07ee54d81fb830207ee3d781fb9aee07ee69a81fb802607ee67081fb8a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce1bb817384e605ce1dc81738a6a10620b8c7af1509049669a8125802e04962688125909604966a28125995e04960e581259976049666a8125899a049642681259a8204962ab81258ac604962b58125908e049600981258aca04962ae812595020496117812585e6049665b8125907604963698125865a1b6a075ca9701d7103c075c37501d72a0c075c0eb024b0a44092c7af00e503ae3d78a84818b228420240bf9a6a02fe54080bf8ca602fe10e80bf893602fe09280bf826a0d1a046ca97011b103c046ca81011b06c4046c08d017f057c05fc485017f0c540c44033952200ce431803394f600ce4508033948e2412005c7bd00170efc005ca810017002c019c3f100672a34019c033017f19ec05fc1a9017f00941924033884600ce01e8033952e00ce1df8033801600ce1f88033951a00ce54080338a4e00ce2928033953600ce0c08033912a00ce0758033952200ce53d8033804e00ce01980bf90be02fe54780bf804a02fe05f80c5929603162ba80c58baa031640480c5886e0f6205fca81017f108c05fc03d017f2a5c05fc3bf017f002c05fc3f1017f2a3405fca91017f00cc05fc85f017f2a3c05fc025017f38d405fc859017f219405fce03017f001c05fc14b017f34d405fc013017f29ec05fc527017f149405fca9b017f03ac05fc7b9017f36bc05fc181017f1efc05fcc35017f1ebc05fca85017f193405fc62d017f0e8405fc2cd017f072c05fcd77017f225405fc479017f207405fc6c3017f0e6c05fcf1f017f3cbc05fc833017f3aec05fcae1017f338405fccaf017f32ec05fc851017f134405fc84b017f351405fc565017f157405fc153017f332405fccc7017f1e9c05fc6cf017f068405fc6df017f1acc05fc1c7017f327405fc64b017f32dc05fc617017f335c05fc4cd017f213405fcd41017f155c05fc563017f15ac05fc847017f37e405fce13017f000405fc0bf018b1204062c493018b2264062cc09018b031c062c217018b12fc062c503018b131c062c857018b34f4062c553018b1584062c1fd018b15a4062cd4d018b2124062c291018b07a4062c3f7018b0cbc062cdf5018b0954062c855018b383c062c5f7018b07e4062ce2d018b0c1c062c55f018b0e34062c543018b2114062c277018b161c062c2cb018b389c062c377018b09cc062ce1d018b14ac062c535018b0934062ca9f018b18a4062c7e1018b181c062c627018b031431240bf884602fe01e80bf952e02fe1df80bf801602fe1f880bf9c0602fe53d80bf8a4e02fe29280bf953602fe07580bf8f7202fe6d780bf830202fe3d780bf9aee02fe69a80bf802602fe67080bf8f7e02fe61a80bf950a02fe32680bf8c5a02fe1d080bf859a02fe0e580bf995e02fe65d80bf90a202fe26880bf909602fe6a280bf8aca02fe2ae80bf951a02fe57080bf9d7602fe1cd80bf9e3e02fe79780bf906602fe36180bf88f202fe00380bf952202fe01980bf90be02fe54780bf9c6a02fe0a980bf8f4e02fe66480bf998e02fe0d080bf838e02fe32580bf8c2e02fe35980bf993a02fe65b80bf99ae02fe26680bf909a02fe6a080bf8aae02fe2b180bf8ad602fe42380bf9bf202fe70980bf800202fe36f80bf8d9e02fe54080bf804a02fe42c80bf90ca02fe40e80bf804e02fe60480bf818e02fe10b80bf897e02fe28180bf898e02fe42b80bf9a7a02fe2a980bf83fa02fe6a680bf890a02fe45480be82a72a040a9c7bf02a730d40a9ca8502a719340a9c62d02a70e840a9c2cd02a735dc0a9ca9702a7054c0b8c45302e321bc0bb41539812054a019c1810067108c019c03d00672a5c019c52500672a6c019c52700670efc019c2a90067232c019ca8f0067108c019c03d00672a5c019c527006729ec019c3bf00671494019ca9b00670604019c2a90067232c019ce3500672344019c0eb00671ee4019cdaf00671ebc019cd77006734d4019c01300673384019c7bf006730d4019ca8500671934019c62d00670e84019c2cd0067072c019c00b006705cc019c4f3006732bc019ccbb00672144019c4d10067212c019cd4500671594019c55d00672a44019c41d0067266c019c3f10067380c019ca8d0067001c019ca81006711e4019c81d00671b0c019c39b00673c7c019cf2f006720cc019cebb00672b84019c0b500673024019c0c70067085c019c22f006732dc019ccd700671334019c84d00673504019c5570067158c019c56b0067211c019c61b006705c4019c481006705dc019ccc90067331c019c7a700670684019c6b30067071c019c4bf0067192c019c503006737e4019c4c70067384c019c85700670004019cd3d0067154c019c561006707f4019c56900673534019c84900670a44019c1e90067055c019c3f700670cbc019cdf500671004019c25500672154019ce0f006701f4019c1f9006738b4019c3070067157c019c38d0067150c019c845006709dc019c58700670b2c019ce27006709cc019c32d006505de69a8177839605de6578177997605de428817789a205de42581779a8a05de1178177996e05de66b8177899a05de42681779a8205de2ab81778ac605de2b58177908e05de00981778aca05de2ae81779c0605de5468177950205de3ab817785e605de41d817785fe05de3698177865a05de0e38177838205de04b858a82e329ec0b8c42302e3) (ReplayFast.packedGroup 6 0x7e405fc855017f37dc05fc87d017f0af405fc29d017f353405fc6bf017f055c05fc1e9017f0fdc05fca79017f095405fc657017f17dc2dc408d94f60236211808d807a023654b808d91420236540808d80e60236229808d89020236019808d8f5e0236542808d95c20236013808d9506023635f808d82ae02360f4808d849e023653c808d8b0a02362bb84ae80e7108c039c03d00e72a5c039c52700e70efc039c03300e71efc039cc3500e71494039ca9b00e71ebc039ca8500e71934039c62d00e70e84039c2cd00e735dc039cd3500e72a44039c00b00e71c8c039cdaf00e71c84039ccaf00e71c94039c4d700e71b0c039c39b00e73c7c039cf2f00e720cc039cebb00e72b84039ca7b00e73384039c02700e71d94039ca7900e70234039ca8d00e7380c039c40f00e701cc05fc479017f02fc065c141019703ac065c85f0197232c065c5a50197200c065c6e901971174065c5510197213c065ccc90197195c065c5790197032c06ec0ff01bb00fc06ecc0901bb353406ec0c701bb0374088c21702230bcc088cde902230444092c70b03ed03ae53d80eb884603ae01e80eb952e03ae29380eb95c203ae29280eb953603ae3d780eb881e03ae03980eb88f203ae54880eb801603ae39180eb9b5e03ae6bb80eb99c203ae39080eb8f7e03ae61a80eb950a03ae32680eb8c5a03ae1d080eb859a03ae36180eb873603ae78f80eb9e5e03ae41980eb9d7603ae54780eb9c6a03ae60480eb818e03ae10b80eb824a03ae3748cc8817f11e405fca97017f2a3405fc40f017f380c05fc721017f32bc05fcc35017f1c8c05fcdaf017f135c05fc6c3017f062405fcd4d017f011405fc8cb017f1ba405fc313017f332405fc7b109b501167018045951a011661a8045950a011632680458c5a01161d08045859a01166bb8045950201166d78045995e011654780459c6a01166048045818e011610b8045824a01166648045998e01163e080458dc201160ce8045826a01163d88045830e0116114804580960116021804584d6011616b804582020112039ca8300e71afc039408d8846023601e808d952e0236570808d8eca023653c808d95220236005808d8e4602366d7808d8a4a023654d808d806602363d7808d99c20236390808d8a4e02361df808d8f7e023661a808d912a0236392808d8e32023626b808d9e5e023678f808d87360236361808d9066023675d808d94f60236013808d91420236431808d8e2a02362c2808d8aee023623b808d836e0236604808d811a02fe54180bf886e16e2046c765011b2a14046c64d011b35dc046ccaf011b023405fce01017d00ce2118033807a00ce54b8033952200ce00580338e4a00ce2928033953600ce1df803395c200ce53d8033804e00ce1ba80338eca00ce53c803382be00ce42f8033919600ce2d28033806603ae0d580eb830a03ae22e80eb8aa203ae42780eb87d203ae2b380eb819603ae38585a880671efc019cc3500673024019c423006700f4019ca9700672a44019c00b00671c8c019cdaf00673384019c52700671494019cae100670efc019c39b00673c7c019cf2f006720cc019c721006732bc019c03301d72a34075ce0301d729ec075ca9b01d703ac0b8c47902e33aec0b8c171033f1ebc0cfcd77033f34d40cfc013033f20ac0cfc2cd033f072c0cfccbb033f21440cfc4d1033f212c0cfcd45033f15940cfc55d033f19340cfc0c7033f057c0cfc85f033f0dd40cfc765033f1b0c0cfc027033f085c0cfc22f033f32dc0cfccd7033f13340cfc84d033f35040cfc557033f158c0cfc56b033f211c0cfc61b033f06240cfcd4d033f153c0cfc561033f15a40cfc849033f37ec0cfce13033f00040cfc1a9033f20bc0cfc19f03631ec40d8ce3303631d6c41d41a9952206a639181a99b5e06a639081a9995e06a666481a9998e06a632c81a98dc206a64c981a98f6206a630581a9897e06a60da81a99bd207f20cfca79033f16940cfcd77033f11e40cfcd35033f2a040cfc723033f36bc0cfc721033f32bc0cfc4d7033f1b0c0cfc82f033f17b40cfc327033f1ec40cfc3b9033f04d40cfca19033f15e40cfc45d033f1ba40cfc83f0bb9062654b8189951a062620781898362062607f818983ca19620afcc0902bf108c0afc03d02bf2a5c0afc52702bf14940afcae102bf2a440afc39b02bf3c7c0afcf2f02bf20cc0afc00b02bf1c8c0afc72102bf00cc0afca8d02bf380c0afca7b02bf2a6c0afc0eb02bf11e40afcebb02bf36bc0afc17102bf1ebc0afc40f02bf0dd40afc02702bf06040afc14102bf001c0afc1ab02bf057c0c4c7bf1869057e415815f859a057e326815f818e057e71a815f951e057e6bb815f8eca057e53c815f9a6a057e657815f89ae057e361815f9d76057e670815f842e057e092815f9992057e663815f8f4e057e375815f8342057e0e3815f8d66057e22e815f8cae057e0af81899a9a03720c0c479030320ac0c0c2cd030319340c0c0c7030338d40c0ca8f030335dc0c0ca9703032a340c0ce0303032a040c0c37503031d940c0c723030336bc0c0c72103031b0c0c0cce1030305dc0c0c181031304940c4c21703131efc61a418194f2060626b8181999206063e081818dd6060609a81818af211720bbc37502ef046c0bbc24b02ef134c12f417394f205ce54d81738a6e)) (q (ReplayFast.packedGroup 6 0x2b84046c375011b2a0c046c527011b1ebc046ca85011b07a4046c335011b026c046ca79011b15d4046c097011b14a4046cc09011b0a44046c3f5011b1ee4046cdaf011b1efc046cc35011b291c046cd4f011b34d4046c747011b380c046ca8d011b2a44046c721011b32b4046c525011b2a6c046c6c3011b0e6c046cf1f011b3cbc046c833011b3aec046c3bf011b3384046c101011b040c046c0e5011b0354046c0e3011b1fdc046c28d011b0944046c7f1011b0704046c005011b01cc046c033011b06dc046c89b011b046c046c905011b169c046c85f011b1bb4046ccc901c101ce5488073992a01ce64980738eb201ce3428073813201ce049807387c613ca005c7bd001500ce6bb8033950a00ce4158033859a00ce0e58033997600ce428803389a200ce425803389aa00ce2ad80338aba00ce7018033993a00ce65b803399ae00ce2668033909a00ce6a380338aaa00ce2b180338ad600ce42380338c3600ce6a080338a9e00ce2b080338ad200ce42480339bf600ce7098033800200ce3268033818e00ce54680338d8600ce75d8033842e00ce4178033897e00ce6648033834a331a005c00b00671bd4019cc09006700f4019ca970067108c019cae10067002c019c4d700672a44019c72100672a04019c03300e72a34039c0fd00e73384039ca7b00e7149c039cebb00e70e6c039cf1f00e71494039cf2f00e720cc039ca9b00e71b0c039c72300e71ebc039c7bf00e730d4039c073011b114c046c451011b0234047c0bf011f11e4047ce03011f36bc047cd77011f34d4047c013011f32bc047ca85011f1934047c62d011f0e84047c2cd011f072c047ccbb011f2144047c4d1011f212c047cd45011f1594047c55d011f031c047c0cb011f085c047cd4d011f08bc047c555011f32dc047c563011f335c047c56b011f1334047c847011f2134047c61b011f3504047c54f011f1584047c569011f2124047cdfb011f384c047c001011f074c047c08f01d70374075cc9501d7324c075c15501d503f6099880e81d7108c075c03d01d72a5c075c52701d7232c075ca9101d7217c075ca8d01d73aec075c72301d736bc075c52501d72a6c075c6c301d73384075ce0301d735dc075c72101d734d4075c39b01d73c7c075cf2f01d720cc075cc3501d72a14075c64d01d718b4075c3a101d70b34075c2f301d70bfc075ca8101d71144075c45301d7135c075c3bf01d72b84075ca7b01d7009c075ca7901d71694075c80301d71174075c5ab01d715e4075c21b01d70834075c6f901d70ae40ea40dd9aee037665780dd950a037632680dd8c5a03761d080dd859a03760e580dd9976037642880dd89a2037642580dd9a8a037606380dd842e037611780dd996e037666b80dd899a037642680dd9a8203762ab80dd8ac603762b580dd908e03762a780dd8ac203762b480dd909203766fd80dd9c26037600980dd8aca03762ae80dd951e037671a88ba819729ec065cce10197108c065c03d01972a5c065c52701972b84065cebb01970e6c065cf1f01971494065cf2f019720cc065ca9b01971b0c065c00b0197135c065ca9101971c84065c72301971ebc065c7bf019730d4065ca81019701cc065c45301971144065c03301970234065c479019736bc065c6530197023c065c6e9199102fe23c80bf9b5e02fe54280bf864e02fe3e080bf9812023e701808f9aee023e69a808f995e023e542808f8c9a023e316808f8742023e166808f8396023e65d808f90a2023e268808f9096023e6a2808f99aa023e266808f909a023e6a0808f8aae023e2b1808f8ad6023e423808f993a023e65b808f99a2023e263808f90ae023e69e808f8aa6023e2b0808f8ad2023e424808f9bf6023e709808f8026023e2b2808f8aba023e30d808f951a023e540808f818e023e417808f842e023e6a6808f8d7e023e0f4808f811e0752046ca8d011b2a14046c64d011b18b4046c3a1011b0b34046ca81011b34d4046cdaf011b2a0c046c6bf011b07a4046c08f011b03f4046cc09011b1e9c046c7f7011b0754046c0c3011b085c046c785018d00ce01e8033952e00ce0398033892200ce21180338a4a00ce54d803380660236293808d877e023644a808d95020236548808d80160236390808d89ae0236570808d94f60236013808d9142023604680bf817e032e4a480cb857e032e2ea80cb94f2032e3fc80cb8266032e21b80cb830e032e02385b8817f0e0405fce35017f2a3c05fc423017f00f405fca97017f2a4405fc00b017f1c8c05fcdaf017f149405fca9b017f1ebc05fcd77017f34d405fc013017f338405fc721017f32bc05fc527017f1efc05fcc35017f2a1405fc64d017f18b405fc3a1017f0b3405fc1cb017f32ec05fc851017f134405fc84b017f351405fc565017f157405fca81017f01cc05fc451017f1f0405fccd5017f133405fc84d017f350405fc557017f158c05fc56b017f211c05fc08d017f0c9c05fcc9d017f32dc05fccd1017f131c05fc857017f34f405fc553017f158405fc569017f212405fcdfb017f15c405fc67f017f29ec05fc479017f228405fc491017f120405fc4d7017f1b0c05fc39b017f3c7c05fcf2f017f20cc05fcebb017f2b8405fc027017f302405fc0c7017f085c05fc4bf017f0e7c05fc83b017f14f405fc55f017f1b4c05fc277017f) (q (ReplayFast.packedGroup 6 0x6e3df801b986a006e701801b995a006e361801b8736006e78f801b9e5e006e419801b9d76006e670801b8926006e248801b88a6006e119801b883a006e289801b89e6006e154801b9326006e4a5801b91a2006e32c801b87ce006e061801b87fa006e17f801b9812006e01a801b8042006e29d859480232a04008c423002300f4008ca9700231ebc008ca850023002c008ca7f00232b84008ca83002307a4008c011003719a400dc4170ccd00462118011807a004654b80118a4a004654d8011811a00463d78011950a00465408011950600460f48011877e004629380118d7e004669a801194f6004654880118016004653f80118e42004601f8011951e00463df8011986a004644a80118e8e004665680118736004678f80119e5e0046419801195c20046670801180360046240801189260046248801188a600462288011848a004660480118f7200466d780118022007e16b801f803e00a63f6802987fa00a6035802980d200a63fb8029851a00a6384802994f200a60b480298dc200a636a80298aea00a638685b6803f093c00fcd4f003f2a0c00fca91003f1c8400fc063003f02b400fc07d003f1e1400fc2ef003f00a400fc01f006500461278011848a004600880659a9e01965418065951e019654280659c06019654680659522019639080658d86019675d8065820201960818065803e01960198065851e01960db8065998e01963d380658f8201964308065809e01960e38065929601962ea80659016019617b86dc807f2a4401fc85f007f232c154401f848a007e541801f950a007e546801f9522007e64a801f8e6a007e3ac801f8d0a007e0b5801f9296007e2ea801f8fee007e0d1801f82b2007e279801f8076007e1fe801f951e007e38b801f85ea09ea00dc423003700f400dca970037149400dca9b0037023400dc7af00372a1400dca8100372a0c00dc1e900370efc00dc52700371afc00dcd4f003734d400dc7bf003730d400dc00b003729fc00dc7470037380c00dca8d00372a4400dc721003732b400dc39b00373c7c00dcf2f003720cc00dcae1003729ec00dcce10037009c00dc3f5003714a400dc3350037302400dc0970037026c00dca79003715d400dc0cb00372a3c00dc7b9003736bc00dc07300370b5c00dc0650037018c00dc46b00371fc400dc2ff0037121c00dc24f00370bf400dc409003700fc00dc011003716dc00dc1690037051c00dc7a70037053400dc7850037007c00d40659502019619a80658136019653c8065950a01963df80659522019653f80658e4201963f680658f920196304806580ca03ae38480eb8fea03ae0d080eb8dc203ae0ce80eb8daa03ae38680eb83ba03ae37180eb83be03ae00380eb8292051a039c6bf00e72a14039c7bf00e730d4039c89500e72a44039c72100e70404039c10300e7038c039c0d500e70394039c7f700e70f44039c07301d70f7c075c03301d71f5c075c8c7036d0236005808d94fe0236211808d807a023654b808d95c202361ba808d8ef602363de808d86ea023604680eb8f5e03ae3df80eb986a038653d80e18846038601e80e1952e038629380e18a4a038654d80e19522038600580e194fe038639080e18f7203866d780e19a6a038667080e1995a038623a80e19082038665d80e190a2038626880e1909603866a280e1802603866bb80e18aca03862ae80e18e8e038670180e1950a038632680e18c5a03861d080e1859a038664e80e1996e038666b80e1899a038642680e19a8203862ab80e18ac603862b580e1908e038630d80e188f2038654680e18d8603861cd80e19e3e038679780e19066038675d80e195c2038601380e19812038607080eb818e03ae6a680eb842e03ae2a780eb897e03ae2b080eb8ad203ae42480eb9bf603ae70980eb800203ae41780eb83fa03ae66480eb998e03ae3d380eb8c9603ae0d080eb8dc203ae36a80eb838e03ae38680eb800e1b8a070ca7f01c32a04070c1e901c30cd4070c09b01c329e4070c57501c31b94070c77f07b10236211808d9502023669a808d86ea023601e808d952e0236005808d94fe02363a3808d9c060236546808d95220236390808d995a02361cd808d9e3e0236292808d8a4e0236797808d9066023654d808d877e0236570808d94f60236670808d804e0236541808d9a9e02363d7808d8f7e02363dc808d950a023661a808d9b5e02361fa808d852202360f4808d9812023619a808d812e023604d808d94f202362ba808d811a038606580e1811e03862d380e18b2e038637680e18b3a03863e480e19992038623580e18fe2038624380e185fe038612780e18812038623380e1807e038600880e1828e03864cb80e1933203860a680e1803e03862e2801b807e006e009801b9aee006e2ad801b8aba006e542801b8c9a006e316801b8742006e166801b8396006e65d801b90a2006e268801b9096006e6a2801b8aaa006e2b1801b8ad6006e423801b8c36006e361801b9d76006e063801b842e006e117801b8692006e66b801b899a006e426801b9a82006e43b801b8ac2006e2b4801b9092006e6fd801b9c26006e000801b905e006e0fe801b992a006e322801b83b2006e0d1801a81972a44065c7210197041c0ac408f835605da046ca7b011b002c046ca7f011b2a04046c423011b00f4046ca97011b) (ReplayFast.packedGroup 6 0x64c054c0a9015702ac056c703015b0d4c35d40ab820202ae08180ab857202ae1888648811f2a04047c00b011f04ec047ca79011f0514047c06f011f2a1c047ca91011f2a0c047ca7b011f0034047c027011f1c84047c747011f06fc047c1b3011f1ebc047c6bf011f2a34047ca85011f0b5c047c1e9011f0a34047c0d5011f0364047c703011f0cd4047c45d011f1564047c481011f0b84047c24f011f0f8c047c0cb011f002c047c06f011f29ec047c027011f16e4047c5f9011f02ac047c5e7011f02cc047c37f011f0eb4047c905011f198c047c80d07c5023617c822a8043002c010ca81004329fc010c1d1004304b4010c52d00430084046c491011b1144046c42f011b0fb4046c753011b1ebc0cc40218ce215b2006c7b9001b29ec006ca91001b0034010c7210043002c010c37500430084046ca97011b2a1c046cae1011b1604046ca79011b0034046c575011b02b4046c525011b2a6c046ca91011b009c046c08d011f0514047c0e1011f0874047ca83011f16ec047c3d9011f226c047c437011f286c047c8e1083d0236005808d86ea0236010808d952e0236543808d95c202362c0808d94f20236006808d8aea0236292808d95360236548808d804e0236046808f92fa023e465808f90be023e26f808f81962412046c00d011b0084046ca97011b2a1c046c08d011f002c047c375011f2b84047c581011f29e4047c575011f009c047c08f01d71c0c22e40cb9136032e27980cb8a66032a070c1af0cc1032e277872a815b1ebc542408d8732123a010c02114f501ce11a8073841212d2010c00d004301cc010ca810043002c010c4e300432a3c010c021152101ce013880680cb0af4032c1c500cb00f41d140639536018e2f28063886e018e1af835880531c843c74021914a233200fc589108500462b58846801b0034008ca870f710036005800d8f72003637f800d804e0036005800d9502003653f800d825a0036008800d83a20036131800d86ea00362c0800d845200361c4800d803e0036293800d8a4a00361df800d94f6003653c800d8af20036548800d805200366a6800d87360036797800d8042003678f800d9066003654d800d8d86003675d800d88f20036604800d995e003669a800d802600366d7800d8df60036378800d8e0600363d7800d8f7e0036523800d903a0036664800d8b4e0036542800d9aee003661a800d831e00360c3800d802e00360d5800d82360036326800d905600362ad800d801a018e12f8063818e018e16680638aba018e4ee8063842e018e0e58063879e018e23f8063845e018e65d8063996e018e66a806399a2018e14d80638506018e4258063909a018e6a280639a82018e2aa80638a9e018e2b180638ac2018e2b580638ad2018e42380639092018e6fd80638ae2018e03180658d2a01960b9806583b2019629e80658502019642b80659a7a01962a480658abe01960fc806590aa01966fb80659c2a019643e8065857a019614e806584fe019664a80658d1e019634e806585a2019630686e280c7046c031c1ab00c72a44031ca9b00c73aec031ca7b00c7018c032c8c900cb13d4032c85f0495018e1cd80639e5e018e78f80639066018e54d80638d86018e54880639812018e53d806388f2018e15180638026018e0058063804e018e08080638206018e06a806381ce018e60c8063986a018e06380638742018e10b8063859a018e11780638396018e65e8063996e018e428806399ae018e14d80639096018e6a280638aaa018e17380638aba018e2dd80639126018e45080639136018e0e280639c06018e3d78063950a018e6bb80638336018e41180638ac6018e6688063909a018e2b580639a82018e42380638a9e018e30d80638ac2018e2b480639092018e6fd80639c26018e01e806383b2018e29e80638502018e42b80639a7a018e2a480638abe018e0fc806390aa018e6fb806390fa018e15e8063853a018e13f8063992a018e347806382b6018e198806387f2018e1168063830a0ee201ec71f14f100a653f802986ea00a630a80298f5e2a12010ca090b75007e53c801f952e007e00f80219386008653d80219536008645280218f760086571802194fe00861318021801600860e88021825a008601380218ff6008623e80218b76008645f8021951a008610f80218df600863d78021921600863c5802185fa00862338021881a00862038021950a0086472802180a200863ca8021887a00860e380218992145200fca7f003f2a5c00fca7b003f29e400fc263003f002c00fc027003f229400fc23d003f0bf400fc21f0b75006e548801b90c619f2008c00b00230dd4008ca81002329fc008ca83002304b4008c61500232a143d7400b8f7a002e211800b807a002e54b800b8a4a002e54d800b811a002e3d7800b8a4e002e1df800b8f7e002e61a800b9522002e005801194fe004639080118022006e06d801b8632006e070801b94f6006e211801b807a006e54b801b8a4e006e1df801b8a4a006e54d801b9522006e005801b94fe006e390801b811a006e01f801b951e006e008801b81b6006e18c801b8dce006e2ba801b94f2006e034801b8e8e006e546801b85be006e540801b8136006e024801b805a006e3dc801b9b5e006e23a801b88f2006e69a801b9c6a006e3d7801b950a006e326801b9aee)))) (q (q (ReplayFast.packedGroup 6 0x9e29380279502009e57080278042009e02580278732009e0068027912a009e04680279506009e05480278da2009e542802794f6009e005802785ae009e013805b8aea016e53c805b8276016a013c00d004f2a1c013c043004f149c013c399004f2254013c08d004f2a0c013c027010502a653d80a9801602a601380a9918e02a646580a9886e02a654780a989c60f62046ca87011b010c046c527011b2a04046cae1011b0084046c399011b2a44046ca7b011b0034046c00b011b009c046c08d0153135c054c1d101530adc054c0a901571b44055ca4f01570c4c055ca85015712e4055c1e901570a2c055c3d101571a44055c1ad0157030c055c4810157114c055c25b0157026c055ca79015715d4055c67301570f64055c6e702d902a604680a9801a02a654380a9808602a629380a9950202a601080a9809602a61cc80a9912a02a653d80a9801602a601380a991a202a607680a9918e02a646580a9885a02a605080a9951e02a653c80a989c602a61ec80a9886e02a624b80a98f1a02a654380a9950202a657080a9873202a626b80a9801602a60e880a9856e02a627980a986f602a634280a984a602a60f480aa811f252c366408d950e0236021808d95c20236010808d8096023635f82d680972a1c025c52700972a44025ca7b00970034025ca810097002c025c0270097012c046ca83011b25fc046c895011b020c046c4e3011b2a3c046c85f011b232c046c483011b1aa4484408394f6020e1ec80838b76020e44d843680972a1c025c2b90097149c025c00d00972a04025c3bf0097012c041c083011b1b44046ca4f011b2a14046c4b9011b07a4046c4e904b5020e0258083801a020e54380838a4e020e1df8083912a020e163808395c2020e53d80838016020e5408083804e020e46380839196020e547808389c6020e1ec8083886e02a2025ca8700970efc025c04b01070034041c52701072254041c2c701072a44041cae1010729ec041ca810107002c041c02701070514041c13b010729e4041c57501070f64041c5bb01071b94041c89b0107224c041c77f01070714041c0e90107137c041c08f151d012e543804b8572012e293804b801a012e005804b9502012e096804b81c2012e005804b9502012e096804b801a012e543804b8a4e012e44a804b858e012e570804b94f6012e013804b918e012e465804b951e012e271804b87b2012e21b80a8808729ec021c02100870034021c49d152100865408021950e008653f802184c60086005802183a200860968021801a00860138021815a008604180218196008644a802181d6008641880218042010e54180438222010e3688043950a010e021804b8096023653c805b80ce016e04d805b8456016e13680f4809729ec025c57900970f64025c43700972004025c89b0911010e6d78043815a010e61a80438106010e0068043804e010e00580439502010e543804394fe010e0e8804384c6010e0658043912a010e07580439062010e01080439506010e08880438da2010e6bb80439a9a010e69a8043995e010e604804394f6010e23c80438546010e1d08043859a010e0e580439976010e54280438336010e66a80438c9a010e0638043842e010e1178043996e010e4118043909a010e6a080438a9e010e2b080438ad2010e424804390a2010e14d80439096010e6a280438aaa010e2b180438ad6010e42380438026010e2ad80438aba010e14a80438526010e54880438626010e15080438d86010e75d80438a4a010e7978043825a010e1cd8043951e010e71a804380de010e046804381e2010e04d804394f2010e2bc804387b2010e21b80439136010e02d80438912010e54680439c06010e40480438f16010e207804385fe010e30d8043830e010e6fc80438086012e025811b9c26046e389811b8002046e6fa811b9c56046e707811b8b12046e713811b8b0e046e422811b871a046e419811b9e3e046e24a811b93ca046e114811b83de1782088ca7b022329fc088c12d02232344088c8c7022310b4088c437022329e4088c57907b10086540802194fe00861318021801a00860108111853e04464138a8e81d70034075c89501d729ec075ca8101d729fc075c26301d7002c075c1d101d704b4075c02701d703ac088ca830223041c088c7fb022310dc088c8a102230f64088ca8d0223011c3ee410794f6041e53f8107918e041e44d81078b76041e4828107808e205a07fca7b01ff29fc07fc7fb01ff10dc07fc8a101ff0f6407fca8d01ff15e401240eb857203ae54080eb94fe03ae13180eb801603ae09680eb801a03ae01080eb951e03ae46580e18da2038652780e1950a038625c80e1884203860f484e881972a04065ca87019729fc065c2630197002c065c12d01970034059ca970167002c059ca7f01670744059c02701670d94059c5bb01671edc1eb408394f6020e5408083950e020e53f80838016020e0968083801a020e01380838a4e020e54b80839522020e4528083810602ce13a80b3808e16ea056c97f152102ae3d78a8481532a0c054ca870153002c054ca810153009c054c74701531ebc054c6bf01532a34054ca8501530b5c054c7310153096c054c1e901530874054c09b01530354054c19701531204054c49301531244054ca7901530a34054c243015319a4054c1950153) (ReplayFast.packedGroup 6 0x2a6c0fdc1eb03f715d40fdc57f03f729e40fdc1fb03ff07e40ffc14703fb06ac01041fb80d207ee0a78a8e83f305040fcc7bf01e907ae1f981eb8e7207ae0f281eb8bea0dfa0a0ca810283030c0a0c26d02830ff40a0c4530281079654d81e58dce07963ed81e59316079618981e58dae0796225818e83bf2a0c0efca9703bf11ac0efc43907a507760b781db9506076e0d4824483b32a5c0ecca8103b3002c0ecca8703b30e740ecc2d503b306cc40841d58f722a1a088ca8102232a14088c1e9022306a408841d39536074e2dd81d387e6074e2eb81d3886e074e03181d3912a074e1a881d393ca074e1ba84b2839b2a040e6c133039b0f9c0e6c26d045503e631180f987e603e654680f98aea009205fca79017f380c05fccaf017f1b0c05fca81017f002c05fcebb017f2a1405fc39d017f353405fcdaf017f11e405fcd35017f07bc05fc3ef017f08ac05fcce1017f051405fc7bb017f1efc05fc895017f30d405fc1c5017f16b405fc033017f02fc07cc0f9039b1acc0e6c7a7039b03740e6c5a5039b200c2a841cb94fe072e1ae86c0827329fc09cc623027315fc09cc77d0b79017e6bb805f82d6017e66a805f82b6017e6a2805f8aaa017e2b1805f8022017e542805f8c9a017e316805f88f2017e604805f818e017e0a6805f993a017e65b805f99a2017e0ab805f9a82017e2a7805f8ac2017e43a805f9bf6017e439805f9a7a017e2a4805f8abe017e433805f9bee017e70a805f8026017e2b2805f8aba017e2b8805f8272017e02f882e837f23840dfc7cf0ff506ee53f81bb8aea06ee0cd81bb8ae617020dacd77036b05ac0daccd5036b056c0dacd45036b15540dac563036b00440daca85036b19340dac62d036b30240dac0c7036b05340dacc9d036b32dc0daccd1036b055c0dacd41036b153c0dac561036b21d40dacdfb036b384c0dac013036b15940dac55d036b15c40dacebb036b0d5429841399aee04e60b5813999aa04e60ad81399a8a04e62aa81398ac604e6008813982aa04e66a081398a9e04e62b0813990ea04e66fd8139950a04e632681398c5a04e623c8139981204e60638139829a04e664e8139996e04e6668813990e604e669e81398a9204e62af813990ce04e66fb81399c2a04e600981398aca04e62ae81398ae204e6417813986fa04e609c81b58b8e10ca0d9c29703670a9c0d541b1952e06c64a2840a835f2a5c0d7c94d035f27041eb41ad94fe06b62ba81ad879a06b623685c0824f242c093c8e1024d06a654281a988d606a2093ca7b024f15d409341ab953606ae54181ab93ca06ae4e181ab843206ae0318604835311a40d4c3fd03531fdc0d4c6310519069654081a5950a069600581a583d20696078828883471c5c482419f8b8e020a0cec62f0c21066e53d819b8aea066e2dd819b87e6066e2eb8062832f29ec0cbc19714fd04f6540813d827a066e22883888333193c53d41978aea065e3ce869e83272a5c0c9ca7f03272a040c9c8290327138c0c9c79f0ef1063e1ba818f85fa063e50384b282ef0bb41754035806a29ea0b9c58d0b1d056e428815a82b321440ac4171839632f20b6c1cb197505ae4208cba82bf085c117415b8536212a0acc4d11095055e141884c82ab1334426414d85820b32045c08b1101036e06d8a9a82932c4c18c414786e62a5a0a0c609150100360068a7a805300a453f40fd81fa29fa092c5cd14f5046e2c58a8082231084540410788422a02078c889152d03b61308a9681d709a454340e9902a29f2070c5a30f91032e2ba85788097175c02540b5876602d2059c4b1152d02b61ba881281570f04484403d803e08d200bcd77002f005c01ec4d1007b212c01ecd45007b2a1401ec64d007b18b401ec3a1007b0b3401ec1cb007b327401eccbd007b335401ec4cd007b213401ecd41007b155c01ec563007b15ac01ec847007b32dc01eccd1007b131c01ec857007b34f401ec553007b158401ec569007b212401ecdfb007b384c01ec549007b157c01ec1f9007b215401ecdf7007b383c01ece2d007b0c1c01ec013007b159401ec55d007b186c01ec001007b20bc01ec303007b00f441240a994fe02a645080a9913602a654680a9886e02a620780a988b20f62046ca8d011b380c046c2ff0f0d0196540806584ce0196096806581420196229838880b70f6402dc5bb00b7226c24b40438086167a025c89d06d9010e65780439082010e65d804390a2010e26880439096010e6a28043993a010e65b804399ae010e2668043909a010e6a080438aae010e6688043898e010e42b80439a7a010e2a9804385ca010e2b58043908e010e53f8043818e010e10b8043873e010e17180438ad2010e42480439bf6010e70980438026010e17380438aba010e30d80438abe010e179804383f2010e17f804390aa010e0e080439bee010e43e8043800a0192013c10701fd002e3dc800a804322943e9400d914a16ea005c7bf0017002c006ca81001b0034010ca8700430084013ca9b004f1494013ca91004f29ec013c49d004f29fc013c12d004f08c405940218042009e5438027801a009e54080278016009e53d80278086009e29280278a4e009e54880278732009e04680279506009e06d8027804e012e26b804b83a2012e025805b8dce016e271805b807e2a3a025c6ff0015009e54380278086)) (q (ReplayFast.packedGroup 6 0x15e5438057852e015e153805783fa015e78f80579536015e36180578456015e1358057998e015e15a805784da015e6a680579b5e015e23c805788ea015e65680579e5e015e0058057861a015e69a805780ae019e2ba80678afe019e53c80679c06019e41980679812019e75d80678f7e019e6bb806782d6019e66a806782b6019e6a280678aaa019e2b180678022019e54280678c9a019e3168067818e019e0a68067993a019e65b806799a2019e0ab80679a82019e2a780678ac2019e43a80679bf6019e70980678026019e2ad80678aba019e30d8067986a019e07a8067905e019e0338ce080af2a0402bca8500af003c02bc38900af0dd402bca8700af0ad402bc29700af08ac02bc26d00af0a9c02bc1ef00af096c02bc4d700af2a4402bc00b00af2a6c02bca7f00af1efc02bc0f300af234402bc1e500af0c4c02bc66b00af0d3402bc9ef0429003e53f800f89ae003e548800f9502003e542800f8016003e0a2800f801e015e17e80578122015e4bf80578b7e015e2e9805789ce015e24780578a36015e1a780578d06015e345805794f2015e54680578e2e015e42f80578e82015e02480578806015e5478057838e015e034805785be015e00480578162015e18f80578392015e02b8075847201d606c80758fee01d60f98075841a01d61d6807580f601d603a80b3816602de05b80c9914a1cea02bc4d700af2a4402bca8100af003c02bc2fd00af25fc02bca7f00af051402bc48f00af380c02bcdaf00af35dc02bcd3500af004c02bccad00af11d402bc16b00af04fc02bcce100af056402bcd4500af159402bc55d00af024402bca8500af139c02bca7900af1d0402bca8d00af100c02bc1c700af1e9c02bccd500af055402bcd4100af155c02bc56300af004402bc61b00af2a1c02bc51b00af217c02bca8f00af01a402bcebb00af3bf402bc47900af3cbc02bc00b00af0c3402bc29100af0a5c02bc2a700af0ad402bcd4d00af2a6c02bc1fd00af07e402bc6c300af3c7c02bc2ff00af207c02bcdf900af384c02bcc0900af20bc02bc7bf1869003e0a2800f950e003e53f800f89ae003e548800f950a003e005800f9502003e007805788a2015e0a1805794f2015e08580578aea015e25580578966015e3738057833a015e0648019852e006615380198dae006638d8a9a801f0514007cdaf001f2a1c007ca7f001f11e4007c475001f135c007ccad001f2a44007ca81001f2a14007cf2f001f002c007c00f0033067400cc8a50033228400cc885003312ac00ccf1f00332a3400cc35100330dd400cc20d0033114c00cc01900af08e402bc1a900af040c02bc10100af353402bcc0900af015c078c57501e329e4078c74101e304ec078cce101e31efc078cc3501e30234078c61f01e31184238408d80160236186808d9a6a023654d808d806620ca02bc19d00af051402bca7f00af2a1402bc6e700af002402bc97100af036c02bc61f00af118402bc1c700af0ff402bc041051900d644a8035822e020a00cc8a100332a3400cc89b0033067400cca7f0033135c00cc29100330a5c00cc2a70033018c00cc399003317c400cc35b00331a0c00cc6d700331b9c00cc70d003315d400cca790033012400cc2330a25003e543800f94fe003e26b800f9522003e540800f950a003e005800f811a003e11c800f8206003e080800f829e003e547800f8192003e2ba800f8afe003e53c800f951a003e3a0800f8092003e034800f85be003e05a800f92fe003e016800f801e006638b80198a260066482801992a20066356801991a200664678019917e0066463801981de00663fd8019818600661fe8019806a00660788019871e006639e80d2801f2a34007ca8f001f2a14007c06d001f0c74007c3fd001f003c00cc01900af07cc02bc1c100af0eb402bc34500af0c8c02bc08500af015c14340198fee00661468019838e006602b801980320c02064ca9101932a04064c14f01932a3c064c145019329fc064c4d701931b9c064c6e5019316ec064c3f3019316fc064c655019325c4064c68701931a24064c65b019317a4064c95101931c5c064c9a701932194064c85901932a34064ca9f019302d4064c1b9019305d4064c14b0193135c064ca8101932a14064c00b019306b4064c357019329e4064c709019301a4064c14701931efc064c0c902bb0ff40aec5dd02bb03bc0aec4b902b902366d7808d9aee023669a808d80260236656808d94fe023623a808d82d60236542808d8c9a0236316808d88f20236604808d818e02360a6808d993a023665b808d99ae02360ad808d9a8a02362b2808d8aba02360a2808d950e023626b808d95220236540808d9e5e0236005808d861a0236148808d852e0236153808d856a02366a6808d953602361cc808d8aaa0236361808d891e02362b1808d9c060236008808d8c3602360fe808d9e3e0236419808d83d602362ba808d94f2023609d808d99c202360fd808d82aa023638b808d9a820236289808d8a9e02364a5808d8ac202363e0808d90ea0236668808d9bf60236439808d9c26023669e808d800202362a4808d8abe0236433808d9bee023604681ff83f207fe03481ff829e2a3a046cebb011907f60fe8a9a83f705140fdca7f03f7135c0fdca9103f72a040fdca8503f7002c0fdc29703f70a9c0fdc2b503f7) (q (ReplayFast.packedGroup 6 0xa34018c04100630fd4018c45100630dd4018c3df00633aec018c0e7006330d4018cdaf0063025c018c0a10063135c018cf2f0063293c018c8bf0063232c018c8c7006306dc018c031007b065401ec48f007b192401ec469007b2a3401ec497007b100c01ec8850b7100c66bb80319a9e00c669a8031995a00c654280318c9a00c63168031916a00c60b6803194fe00c654180318eb200c664e8031996e00c666b803182b600c66a280318aaa00c62b18031802200c600980318ab600c62ae8031981200c606380318e8a00c6281803182ae00c66a080318a9e00c62b0803190ea00c66fd80318ae200c678f8031852200c653d803194f200c62ba8031950200c60f48031801600c6186803199c200c6334803190e600c669e80318a9200c62af803190ce00c601e8031848600c6127803182d200c624b8031806216da01ecdfb007b37dc01ece15007b38d401eca8f007b118c01ec469007b11ac01ec077007b2a6c01ec5a1007b071c01ec1c1007b3aac01ec20f007b164c01ec055007b068401ec51d007b0cb401ec273007b332401ec203007b38ac01ec1e7007901065408041812e01060508041950a0106541804183d20106005804184360106020805980b201e60488079812601e604c807980e201e62558079838201e60ce8079810a01e60a7834080b32a0c02cc1a900b3071c02cc1db00b30274259404f94f6013e541804f8b76013e02d804f833a013e450804f8c92013e129804f951a013e0278059838e0166204805988a212aa014ca8500532a04014c00f00532a0c014c1e9005329fc014ca9100530cd4014c375005300a402cca9700b3254402cca7b007701e454b4031950a00c617e8031928600c64a5803183be00c6442803187fa00c62dc8031851a00c6152852e80531ee4014402f85220ab2014ca8100532a14014c00f00532a0c014c1e900530cd4014c453005308ac014c09500530dd4014c1450053135c014ca7f00532a44014c00b00532a1c014ca7b00530b4c014c2910053040c014c1a90053076c014c24f00530164014c97f00531efc014c029005f15d4017c57f005f29e4017ca8d005f0124017c02f00630f7c018ca4f00632344018c8cb00632a3c018c2df00630f9c018c0c100630ff4018c03b00630e3c018c07d00630d4c18f402f92fe00be541802f950a00be148802f849e00be26b802f851200be1e8802f851600be018802f871e00be06b802f81b200be54d802f87aa00be017808f807e0202014ca7f005316fc014c08f0dc9003e26b800f94fe003e548800f9502003e0078029813e00a604d802994f200a653d80298aea00a61ec8029805202be54b80af92a202be45280af8d021a7a014c4d70053003c014ca81005329ec014c09f005329fc014c09b005329e4014c57500530f64014c5f500531794014c37f00532a44014c00b005325fc014c029015f19a4057c6e7015f02bc058ca4f016302b4058c19d033102be5108082801f29ec007c7b9001f2a04007c00f015f2a5c057ca85015f29fc057ca91015f2544057c8a5015f0f5c057c4d7015f1764057c029015f0dd4057c32b015f0ffc057ce03015f17ac057c5d3015f1df4057c219015f07a4057cd4d015f06bc057c1b1015f072c057c179015f0e9c057c23d015f2a6c057c1f3015f3cbc057cf1d015f002c057c30d015f1234057c593015f1964057cce1015f11e4057c475015f32b4057cd35015f36bc057c7bf015f16d4057cc09015f3aec057cc35015f10cc057cefd0b3d003e0078a7a80eb2a6c03ac075015f0f54057c73f088d01d63b58a84801f1ee40074067833a015e4aa8057951a015e540805786ea015e0568057866a015e03880578722015e0f980578382015e2dd805787e6015e0028057823a10da007ca7f001f135c007ca91001f2a04007ca85001f003c02bc22b00af0e2402bc1f100af114402bc05700cf0bf4033c97f00cf123c033c51b00cf2a34033c85f00cf100c033ca8f00cf071c033c77900cf0024033c35d00cf160c033ca7900cf01a4033c76100cf19ac2df40578016015e540805780ae019e5428067801e019e1c4806788a6019e228806786ea019e115806783e2019e0f7806783e6019e12d806794fe019e26b80679522019e0338075833a01d64508075910a01d6546807580ea02be2ba80af8bfe02be53c80af848202be02480af8d3602be35680af8466144a03ac00b00eb221403ac35100eb228403aca8d00eb226c03ac8a500eb067403aca7f00eb135c03aca9100eb01d4057c61f015f1184057c1c7015f0704057c009015f0014057c6e7015f1f2c057c68b069901d626b8075952201d64bf8075953601d653f807581b601d60a486e680cf2a04033ca8500cf0e24033c45300cf1144033c37500cf08ac033c1f100cf07cc033ca7f00cf2a44033c14f00cf2a3c033c06700eb15d43bb40679522019e0a78067951e019e53f8067950a019e00580678caa019e2dd806787e6019e39c80678e2e019e43180678bea019e1bf80679216019e0338075953601d61e3807592fe01d65278075897201d609b8075866601d628c8075894e01d622f807588c201d653c8075838e01d60348075815e1d8a033c02100cf198c033c12700cf1744033ca7900cf051c033c0691069015e5408057950a015e548805794fe015e007805784b6) (ReplayFast.packedGroup 6 0xee30d803b9a7a00ee2a9803b8ac200ee43a803b8a9200ee2af803b90ce022a018c95100632a5c018c2fd0063015c017c5bb005f1ce4017c5d7005f0c14017c8bf005f109c5274029800200a65408029952200a64a88029952e00a6133802994f600a654380298d7200a6357802985fa00a6005802990be00a64658029829e00a64848029833a00a644d8029872600a64428029815a00a6228802988a600a61a88029949e00a609b8029823e00a6006802981a6020a006ca85001b0a4408840098456002613686f280032a04000c00d00030004004ca830013095c0ea40018f72000653f80019522000639080019b5e00066bb8001801a00065408001950e000612b80019a9a000669a8001995a000653f800188ea00060b58001950a00065488001846200061328001952e00064e0800194f6000645280018362000632c800199aa00060ad80019a8a00062aa80018ac600060088001802600062ad80018aba000632680018c5a0006604800188f200060638001829a000664e8001996e0006668800182ae00066a080018a9e00062b0800190ea00066fd80018ae2000679780019e3a00060058001861a000622480018476000624680018b2600062f58001938600061ba8001805200064588001832e000675d8001951e000671a800194f200060c9800180d200063bc80018952000667080018d0e0006344800186ba00063be8001827200064398001801200061f98001951a000670180019a7a00062bd8001809200063b0800185be000670980018a92000601680018f7e00060a18001800200be2af802f986a00be0e3802f90ce00be3a2802f8c9600be6fb802f8a7a00be6f8802f9c1e00be13b802f9c1600be716802f853a00be714802f803e00be15e802f913e00be2a6802f8afa00be43c802f872a00be75f802f82e600be1cb802f9d7a00be2cc802f82ee00be412802f82a200be1dd802f8a721652014ca7b005329fc014c09f0053026c014ca79005315d4014c69f00531df41ec400f8e7e11ea006ca85001b0034007c00f005329fc014ca9100532a5c014c95100531ee4014ca9700532a04014c00b00532a1c014c39d00530b54014c29700530d94014ca83005308ec54d400f94f6003e542800f8016003e540800f801a003e0078029950600a61ce87b8801f1ee4007c00d001f2a04007ca7f001f2a44007c97f001f2a14007c00b001f2a1c007c2d5001f0a5c007c2a7001f2a6c007c00f0053027c014c09b0053193c014ca7900530674014c89b005315d4014c3d90053020c014c5e5005322fc014c895005313d4014c419005302b4014c9ab0c7d003e53f800f9522003e390800f9502003e014800f83de003e543800f950a003e006800f8016003e16a800f852e003e54d800f854e003e1ce800f94fe003e548800f92fe003e018800f801e00be2ba802f89c600be53c802f951e00be2c0802f90be00be465802f829e00be1ba802f949e00be484802f8bfe1402007ca81001f2a14007ca91001f29fc007ca87001f0034007c00b001f0b54007c297001f0e74007c2a7001f07f4007c97f001f003c017c375005f0e24017c145005d003e542800f9522003e4bf800f801e00ee14b803b953600ee53f803b81b60522018cdaf006335dc018c00b00632a04018ca8500630034018c39d00633534018cd35006332b4018ca7f006311d4018c16b00631934018c62d006311e4018ca8700633024018c0c700630534018cc9d006332dc018ccd70063056c018cd4500631554018c56300630044018c0130063156c018c55d00630b54018c029006309ac018ccc700633344018c15700633504018c54f00631584018c875006337ec018c57100632a44018c29700630a9c018c1fd00633c7c018ca9b00631b0c018cebb00633cbc018c30d00633384018c873006334f4018c5490063157c018c867006337dc018ce1500631efc018cc3500631d14018c53d006309dc018c29d00630af4018c87d106500be53f802f8b7e00be383802f801e00be17e8066805329fc014ca91005325fc014c72100532a04014ca8500530cd4014c375005308ac014c14500532a1c014c00b00530034014c2d5005329fc014ca910053003c014c575005329e4014c13b005329fc014c00b00532a14014ca9100532a04014c00d00532a1c014c2d500531fac014c22b00530514014c33500530dd4014c00f005315fc014c29700530e74014c2a7005307f4014cf1f00533024014c1010053040c014cd4d005336bc014c479005311d4014ccad00533cbc014cce100531efc014cc350119003e14b800f94fe003e06d86e6801b29fc006ca91001b2a14006ca81001b135c006c00f001b2a0c006c1e9001b00a4006c09b001b29e4006ca7b001b0034017ca97005f2544017c10b005f00ec017c1450f99003653f800d95020036014800d94f6003604d800d94f200362ba800d8142003604f800d950a0036007800d950600360f4800d89ae0036005800d801a00be403802f80b600be0178031849e00c6235803187fa00c63fb8031809e0a32006ca91001b25fc006ca81001b2a14006c00f001b2a0c006ca91001b00a4006ca87001b0a44006c00b001b0b4c006c0e5001b038c006c09f001b29fc006ca7b001b026c006ca79001b15d4006c00d006307a4018c0d500631fdc018c3d10063))))) (q (q (q (ReplayFast.packedGroup 6 0x67402cc8a100b3226c02cc39300b3221402cc0ed00b3380c02cc45100b3114c02cc45f00b3118402ccd4d00b31a9402cc1c700b3228c02cc3fd00b3167c02cc7a700b3132402cc28700b3037402cc82d00b302e402cc85f00b3232c02cc1c100b302ac28c404f950a013e14b804f805e013e2bb804f960a013e546804f8b6a013e092804f816a013e2fa804f8bca013e1bf804f949e013e485804f8cde013e25c804f826e013e416804f8ff6013e1e3804f8912013e47a804f8a8a013e2a3804f91ee013e384804f855e013e0de8270806b2a0401aca85006b2a4401ac001006b25fc01ac263006b225401ac035009f00c4027c025009f2a34027c863009f0f84027ca69120d00d60058035950200d644d8035912600d61c98035910a00d60e2803588a200d6229803588be00d623080358a0e00d62888035800600d602781c680632254018c02f00632c14018c7fb0063231c018ca4f00632974485400d9e3e0036543800d805200363df800d986a0036018800d9d760036604800d82020036081800d99c2003601e800d950a0036540800d80020036131800d94f6003623c800d952200364bf800d9b5e0036657800d85fa0036797800d80160036186800d9a6a003654d800d8d86003601a800d807e0036419800d801a0166019805994f2016601280598e3a01661558059951a0166700805988a201666a68059929201663e080dc801b002c006c30d001b3c7c006c833001b2a6c006c6c3001b3aec006ca81001b2a1c006c263001b36bc006ccaf001b34d4006c8a1001b0e4c006c885001b380c006c451001b114c006c00d00b3353402ac055011900ce5408033952200ce0008033950e00ce4bf8033912a00ce604803388f200ce13180339b5e00ce69a8033805e00ce2bb8033960a00ce54680338ff600ce05a8033918e00ce2448033949e00ce1898033901200ce25c80338f6200ce0d280339a9a00ca01aca87006b1efc01ac03d006b2a1401aca81006b000401ac263006b29ec01aca91006b00d402cca7900b3009402cc1cd00b32a3402cc8d1119100d65438035950a00d614880359a9a00d60188035856a00d61538035953600d636180359e3e00d601480358f7e00d661a8035981200d60808035820600d66708035950200d6000803584c600d653d803588f200d6548803592fe00d617e80359e5e00d60058035807e00d602b8035806a074a02bc00b00af0c3402bc83300af3aec02bca8100af2a1c02bc26300af36bc02bccaf00af34d402bc57700af032c02bce0300af023402bc13500ab230406e404f87fa013e1d6804f91720702018c03d00632a14018ca8100630004018ca870063098c018ca7b00632a44018c97f006300a4018c00b00630b4c018c7eb00630eac018c2390063073c018c1d700632a6c018c2a700630a54018c0090063281c018c94f0063282c018c7bf00632254018ca8d00631bcc018c02500630504018c1e30063129c018c08300630494018c56f00610026540800980020026543800984c6002600580098472002654280098012013e1ba804f844e013e136804f8f7e1bca004ca8100130004004ca870013098c004c00b00132a14004c3ab00130c34004cf2f00131fac004cf1f001320cc004c23900130a54004ca9b0013075c004c2d300133534004cce1001329ec004c47900132a44004c97f001336bc004ccaf001334d4004c7bf00132254004cc3500131bcc004c009009f0504027c133009f05bc027c1e3009f29e4027cc93009f129c027cc09009f020c027c577006501060ce8041910a010603d82ee807b2a4401eca8f007b232c01ec839007b2a3c01ec8cb007b2a4401ec85f007b2a1401eca81007b000401eca87007b098c01eca7b007b046c01ec97f007b0bf401ec00b007b053c01ec909007b067401ec89b007b0e4c01ec0ad007b114401ec453007b293c01ec4b9007b047c01ec003007b00f4020ca9b00830a5c020c3c700831074020c43d0a3100f601f8a8e80630bf4018c947006324fc018ca030063253c018ca8d006300c401eca8f007b1bcc01ec009007b030401ec141007b05ec01ec38f007b08941774031953600c642f803187f200c61f28031933200c6082803181f600c62f780318b361e5a014c0290f7100be0178a7a80530004014ca8100532a44014c95100532a5c014c26700531ae4014c2fd0053002c014c97f005300a4018c09f00630284018c09700630664018c083006329ec018c19d00632214018c005006302b4018c1c1006322543f24029950e00a65428029800200a6548802992a200a654b8029805200c65478031950200c64aa8031951a00c601280319d7600c605a803184ce00c653d803188f200c608d80319b5e00c64a18031929600c632c80319c0600c678f80318d7200c623a803185fa00c632680318c5a00c66bb80319e5e00c60058031861a00c669a8031981200c60638031829a00c664e803182e200c666a803182b600c66a28031806200f60ce803d913600f61c9803d910a00f6056803d88a200f6006803d806a00f66a6803d953600f6246803d852e00f630f803d914600f62c9803d838e00f677e803d899200f603a803b802600ee2b2803b8aba00ee670803b8f7e00ee0aa803b986a00ee6a0803b8e8a00ee2ab803b997200ee2b1803b99a200ee008803b90e6) (ReplayFast.packedGroup 6 0x7e186801f9e3e007e00f8035891a00d62c98035806600d6442803580b200d62308035886a014a019c14f0067013c547401f950a007e14b801f9502007e53d801f8136007e53c801f8142007e548801f8002007e4bf801f84c6007e005801f8062007e1c9801f910a007e108801f88c2007e283828880272a04009c00d002729ec009c09b002729e4009c09f00272a44009c97f00272a6c009c8950027020c009c567002715bc009c013003f251c00fc93f003f280c00fca0b003f049400fc7fb003f231c00fca4f003f0c4c00fc489003f242c00fca5b0069004e0068013803e004e06a8013950e004e08080138206004e540801394f6004e04d801394f2004e04f80139522004e000801392fe004e54d8013912a004e04180138aee004e02380138052004e3df8013986a004e670801384c6004e657801385fa004e79780138016004e18680139e3e004e0098033807e00ce4198033951e00ce0198055833a01561c98055910a015617780558422015610d805588a2015605280558fee015614680558796062a009ca870027007c009c10300272a04009c00d002729ec009c09b002729e4009c09f00272a14009ca9100270004009c97f00272a6c009c8950027020c009c57700271b0c009c02900271efc009cc3500273024009c2fd00270a44009cd4d002500f60a78a8e803f2a0400fc00d003f29ec00fc09b003f29e400fc09f003f2a1400fca91003f000400fca87003f25fc00fca9b003f225400fc083003f15bc00fc567003f15dc00fc263003f00a400fc2fd003f002c00fc239003f0a9c00fc01f007b251c01ec93f007b280c01eca0b007b058401ec125007b231c01ec313007b122401ac1c9006b1fcc01ac545006b0f3401ac709006b1b243cb401f950e007e542801f9502007e000801f84c6007e005801f8472007e3f5801f83ae007e169801f9a9a007e54d801f8d86007e3df801f986a007e604801f94f6007e54880139e3e004e5438013950a004e14a80139536004e670801388f2004e540801392fe004e13180139b5e004e65780139e5e004e0058013807e004e04680138022004e64a80139926004e003801388a2004e3588013803212ca008cebb0023002c008c30d002320cc008cce1002332bc008cd350023380c02a400d95020036542800d95220036000800d950e00364bf800d84c60036014800d85fa0036005800d8236003653d800d807a00360068011825a004621d80118e2200461f7801181d600460e88011827a0046037801186ea00460f9801183de00461538011852e0046136801184d600460c380118ea600463df8011953600460238011885200460778011912a00460418011838e00464688011875a004619c8011910e004617d8904801b00f4006ca85001b2a04006c001001b2a1c006c263001b29ec006c479001b046c006ca91001b36bc006c029001b32bc006c2fd001b1934006c62d001b35dc006cf2f001b002c006c30d001b34d4006c013001b3384006cc09001b3aec006c0c7001b0534006c16d001b0564006cd45001b1594006c55d001b0034008c3750023063c008c1850023281c008c227002312b4008c39300230e24008cf1f002307cc008cd4d0023053c008c13500231554008ce3500231f04008c3270023158c008ccd500233274008c011003f055400fccb7003f350400fccd1003f153c00fc873003f158400fcd3d003f21d400fc549003f37ec00fc55f003f15c400fc867003f37dc00fce15003f00d400fc45f003f1a9400fcefd003f071c00fc6d3003f38ac00fc01f00cf1efc033cc3500cf1d14033c53d00cf09dc033c29d00cf0af4033c2c500cf0ba4033ce1100cf0b64033c59f00cf164c033c60f00cf1234033cf3300cf1b0c03940359b5e00d66bb80359a6a00d654280358c9a00d6316803588f200d65438035981200d60638035829a00d60008035864e00d664e8035996e00d6668803590e600d669e80358a9200d62af803590ce00d60b6803582b200d66a280358aaa00d62b18035802200d600980358aca00d62ae803599aa00d60aa80359a8200d62a780358ac200d643a80359bf600d62b88035952200d60058035950200d61c98035829e00d678f80358f6600d675d80359e5e00d61868035953600d63618035906600d628e8035838200d6161803583c200d670081b4801b00f4006ca81001b0004006ca7b001b2a44006c97f001b003401ac947006b24fc01ac94f006b282c01aca8d006b009401ac02f006b2c1401ac567006b15bc01ac591006b16d401ac125006b179401ac37f006b293c01ac90b006b19bc01ac137006b10dc01ac489006b151401ac547006b1c2401ac3cd006b06f401ac119153d0036543800d805200363df800d986a003675d800d98120036670800d807a0036542800d95020036000800d84c6003653d800d88f2003608d800d952200364bf800d9b5e003617e800d9e5e0036005800d861a003669a800d9e3e003600680359dfa00d601a8067891a019e2c9806780b2019e0a78067809e019e53c8067804a019e38e80678556019e0998067951a019e700806788a2019e22980679a9a019e11580679292019e352806783e6019e3e080678b3e019e39980dc80b32a0402cca8500b32a1c02cc26300b30a5c02ccefd00b33aec02ccdaf00b3002c02ccd3500b3)) (q (ReplayFast.packedGroup 6 0x9e44a80278066009e04f80278332009a019c06f00672a04019c001006704b4019c81d0067099c019ca9100672a14019c11b006704f4019c3ef006707cc019c26d006709ac019c1c300671efc019c429006703bc019c1c70067144c019c3ad00670ce417d4031800200c6006803187ae00c65408031952200c64bf8031903a00c61338031829e00c65478031806200ce45f8033918e00ce00b8033886e00ce546803381f200ce43180338a3600fa018c90500630004018ca8100632a44018c00d00630f5c018c14f00632a3c018c86300632a34018c02500631f5c018ca87006325fc018c90b006300c4019ca9b0067295c22340318062013a006ca7b001b2a44006c00d00670004019ca81006700cc021c26300871c8c5434017917e005e4658016806b22fc01ac8cb006b231c01ac37f006b2a3c01ac5c90ff500ce0068033952200ce3918033950200ce5428033801a00ce26b8033801600ce5488033936200ce00080338d6e00ce17e8033950e00ce16a8033852e00ce021803386ea00ce01a8033806600fa021ca870087002c021ca8100872a14021c00d0087135c021c2cf00873024021c2d500870a5c021ca9b0087040c021c29500870a9c021c39d00872a44021c9a9008726c4021c9af00870004021c6b700870bf4021cf2f00870c34021c78900872254021c03f00870674021c8a500872284021c89b0087224c021c03500872064021cf1f00872a34021c419008710dc021c4510087114c021c4990087180c021c68d008720cc021c0fd008723f4021c0a90087086c05f403f920a00fe32a803f918e00fe023803f8ff600fe0c3803f960a143a00fca7b003f106c00fc131003d00d64528392801b00343dc4017951e005e3fd8017886e005e45780248027118421a400d85fa0036000800d95220036540800d950e0036131800d801a004e54b8013929e004e546801394f6004e45280138026005e1ba80178eca005e53c8017802e00a60fa8029843e16ea00bca81002f002c00bca85002f2a4400bc001002f2a1c00bc263002f003400bca97002f251c00bc93f002f29ec00bc94f002f2a3400bc013002f27ec00bc9c3002f0dd400bc765002f29e400bc8a5002f11e400bce03002f196400bcf1d002f25fc00bcdaf002f00a400bccaf002f193400bc62d002f35dc00bcf2f002f0c3400bcd35002f338400bc017006b027c01ac0a1006b025c01ac125006b302401ac0c7006b053401ac5bb006b16d401ac7fb006b164401ac56f006b179401ac8bf006b209401ac033006b0eac01ac0e7006b3bf401acebb006b241401ac66f006b198c01acc35006b28dc01ac9a7006b123401acef5006b045401ac593006b07dc0214033917e00ce54d803391c200ce50d80de802f338400bca81002f2a1400bc001002f2a1c00bc263002f2a3400bca7b002f004c00bc375002f1d9400bca79002f2a5c00bc9c3002f229400bc479002f380c00bcf1d002f36bc00bcf2f002f002c00bc30d002f34d400bc11b002f076400bc38b002f12b400bc1d7002f04d400bc7bf002f353400bc1b3002f3bf400bc327002f30d400bc239002f040400bcc09002f3aec00bc08d002f005c019c6a50067167c019c59300671234019c1bf0067242c019c8bf003f1fec00fc437115d004e54b80139502004e54280139522004e0008013950e004e4bf80138016004e3c48013914a004e3c880138882004e54d8013852e004e4588013951e004e0128013805e004e58280138b6a004e2f2801386fe004e52780139216004e25c80138246004e0b18013905a147a006ca81001b2a14006ca91001b0004006ca87001b25fc006c263001b0bf4006c00b001b0034009c09f0027026c009ca79002729ec009c013003f03ac00fc21f003f0a5c00fc083003f16ec00fca9b003f067400fc0ad1129004e5408013801a004e53d8013812e004e0508013813e004e0008013950e004e13180138052004e17e80139522004e54280138016004e009801f86ea007e0c7801f830a007e503801f8726007e3d9801f8b76007e2da801f847e007e1fe801f8382007e023801f8bea007e2f2801f951a007e1bf801f9216007e482801f8346007e0a7801f934e007e547801f875a007e00f8033875600ce14b803388be00ce2658033878e00ce0818033820200ce071803385aa00ce1e8803380a600ce1438033875200ce0e78033841600ce0408033864600ce0c58033838e00ce00a803385ba0c7200fc00b003f000400fca81003f0dd400fc7b3003f025c00fca8f003f0eb400fca87003f3aec00fc0a1003f070400fcf1f003f338400fca7b003f11e400fcc09003f2a1400fc263003f36bc00fccaf003f3cbc00fc30d003f2a6c00fc833003f1b0c00fc01f0067040c019c1010067038c019c0e7006730d4019c18900673534019c04500670234019c0110067073c019cc950067324c019c3eb00670594191401f8016007e11c801f854e007e51b844a80272a04009c00d002729ec009c09b002729e4009ca9100272a1c009c97f002700a4009c2fd0027004c00fc01f0067282c019c0310065007e540801f8002007e543801f84c6007e005801f950a007e1d5801f81aa007e14b801f8f7e007e61a801f99c2007e53d801f88f2007e604801f8136007e53c801f812e007e050801f9522007e4bf801f9e5e) (q (ReplayFast.packedGroup 6 0x7e54d801f8d86007e000801f9502007e546801f804a007e548801f950e007e4bf801f9b5e007e54b801f8016007e133801f833a007e207801f8956007e228801f86ea007e78f801f9e5e007e186801f8a36007e223801f9066007e38b801f9326007e286801f862e007e75d801f85c2007e0a9801f8baa1962004ca910013002400fc723003f2a0400fca85003f000400fca91003f002400fc4d7003f25fc00fc027003f0dd400fc00d003f002c00fca87003f098c00fc765003f053c00fc2d5003f29e400fc2a7003f0a5c00fcebb003f302400fca9b003f08ec00fc01f0053074c014c57700532c14014c0cb00532a34014c5b500530514014c5f500531794014c0350053198c014c9c30053087c014ca9b00532a04014c0010053098c014ca8500532a44014c37500533cbc014c00b00530c34014cf1f005312cc014c3510053018c014c9d100530604419401f881e007e19f801f951a007e2bb86548013009c004ca4500130004004ca810013002400fc263003f1ee4543400980121ee200bca8f002f217c00bc8cb002f007c48840138bde004e2b383f28013009c004c37500130034004c00100132a44004ca8500133cbc004c00b00130c34004ca87001336bc004c14f00132a3c004ce3500130024009ca9700273c74009c23d002717ac009c9c10027270c009ca9b00271234009c9e9002727ac009c3ab00270a5c009c59300271964009c2d500273aec009c1d10027146c009cefd0027111c009c01b00273384009ce030027004c00bc09f002f039c00bc5b5002f30d400bc783002f353406740139386004e4e0801386ea004e5408013950a004e69a80138236004e1c58013895a004e09a801382fe004e3df80139a9a004e19380138d4a004e6578013986a004e02f859e80132a44004c00100130034004c14f00132a3c004ca8700132a04004ca850013009c004c37500131d94004ca7900132074004c013001300a400440139386004e4ff8013950e004e54080138016004e0098017873a005e16a8017854e005e14b80178366005e0318017813e16d2009c9c300272074009c3750027002c009ca810027146c009c4470027006c009c71700272a34009c0b50027005c009c013005f027c017c097005f16ec017c7fb005f011c017c005005f0704017c38f005f197c25b40139386004e4ff8013950e004e1ba80139502004e00580138236004e1c580138432004e2568013826a004e0f980138366004e4858013805e004e1e38013837e004e21e80138a2e004e0098518805f2a6c017ca6703550026013800986ea002600580098002002640e8009896600261a880099502002678f800999c200265488009829e00265438009950a00263b2800994f2002623c80099e5e00266048009801200be3f5802f873a00be16a802f820600be080802f9a9a00be153802f852e00be0cd802f953600be0e9802f8d8600be3df802f986a015a004cc090013009c004c3750013002c004c00100132074004c4b300130d44004ca8100131ecc004cf1f00132a44004c00d0013053c004ce3500132a3c004cdaf00132a1c004c47900132a14004c1d70013146c004c4470013218c004c85900132a34004c0b500133aec004c009005f027c017c097005f0664017c5bb005f16d4017c125005f0b0c017ccaf005f011c017c5f5005f1794017c005005f00d4017c1c5005f242c017c9d1005f00bc019c615006708a4019c18b006707bc019c033007f08e401fc043007f039c01fcc35007d010e0028043950a010e2658043878e010e534804391ea010e28c80438c56010e4c880438fd2010e08785e0807f2a4401fc863007f380c01fca8d007f2a1401fc001007f1d9401fca79007f35dc01fcf2f007f002c01fc30d007f2a6c01fc833007f1b0c01fc993007f14340c6403386a200ce153803380321782017cce1005f36bc017ca87005f2a04017ca85005f3cbc017c00b005f04d4017c7bf005f082c017c327005f30d4017c02f006708e4019c1a900670a24019c10100673534019c4cb011900be670802f9b5e00be543802f950a00be148802f852e00be14a802f9a9a0232004ca850013002c004c00100132a04004c81d00131ecc004ca9100130034004ca870013146c004c86300132a34004c0b500130ff4004c1d7001312cc004cf1f00133384004cdaf00133cbc004c389001312b4004c22700130514004c17f001305bc004c7bf00133534004c1f3001332bc004c009005f324c017cc35005f0b0c017c3ad005f0404017c2b5005f03bc017c08d005f01ac017c45f005f132c017c709005f069c23240278f72009e00080279502009e006802787ae009e133802788f2009e5488027950a009e79780278016009e543802792fe009e0a78027951e009e013802f89ae00be3f5802f873a00be16a802f820600be080802f9a9a00be153802f852e00be604802f953600be361802f912a00be018802f90c600be19f802f951a00be012802f805e00ce2ba8033843e00ce67080338f7e00ce61a803380ae00ce3e88f1e80632414018c9070063231c018c60b0063239c018c7fb00630714018ca5f0d19009e54880278002009e00680279502009e1eb802784ce009e0a78027951e009e5428027950e009e4bf80278016009e0188027825a009e075802783a2009e14b80279536) (ReplayFast.packedGroup 6 0xae036802b8eda1c2200fca7b003f229400fc001003f0ef400fc00b003f2a0400fc97f003f00bc00fc4f7003f00cc00fc263003f1d9400fca79003f1ebc00fca85003f009c00fca9b003f0a5c00fc3ab003f20b400fc2d5003f040c00fc101003f00ac00fc029003f073c00fc017003f053c00fca8d003f17d400fc023003f109400fc035003f242c00fc905003f1c5c00fc01f0077027c01dc64f0077035401dc5bb00770f4401dc0470077082c01d401f951a007e54d801f8016007e540801f8712007e0bd801f82fa007e232801f8f7e007e00f803f867600fe16d803f81de00fe1e3803f87fa00fe23783328077002c01dca81007708a401dc1f10077071c01dc3610077028c0c54033950e1ee200bca8f002f229400bc04b002d00be540802f801600be53d802f8f5e00be542802f86ea00be013802f800200be226802f8f1200be54d802f897a00be220802f93d600be452802f88b600be548802f8a7e00be546802f805e00ce14b8033905a00ce0b18033878e00ce4858034805f2a1c3dc402b8aee00ae3d1852080530fcc014cb050b69009e54080278002009e3dc8027950e009e01380298f5e00a654280298056138200fca8d003f2a3c00fc31d003f0c0400fc061003f007c1a240278f72009e54380279502009e541802784b2009e00080278016009e3d78027950a009e1698027873a009e0f480278522009e1e88027817a009e06a80278186009e1158027866a009e0b7802788b6009e24381c0804b2c64384402388561eaa00fc02301dd005621e83e0800300043d7401194f600462ba8011802200562eb8082802329ec008c5750023067c182400d852e003654d800d95020036450800d8702003620a800d818a0036004800d951e0036468800d94f2003604d81cc80132284004c863001315dc004c907001301fc2dd4001952200064bf800194f600063dc800195020006000800980120036541800d84b20036542800d83d20036005800d950e0036169800d873a0036148800d801a004654b8011914a00460088015813e0056050801581aa00562da801587a200561ef8015802a007e3e6801f87f6007e527801f849e007e4638496802b2a5c00ac8a5002b2a1400aca81002b2a0c00ac291002b004400ac09f002b16d400ac0a1002b096400ac1e9002b086c00ac16f002b04a400ac253002b0fec00ac9c3092d004654b801195020046541801184b200460f48011820e004610c801182de177a006c00b001b2a04006ca85001b2a0c006c39d001b135c006ca87001b0964006c2d3001b0a44006c2ab001b29e4006c1e9001b2074006c00d0023027c008c0a100230354008c7f70023004400ac615002b114400ac3f7002b094c00ac05b002b011c00ac57503150046541801184b20046542801183d2004609a81dc801b2a0c006ca85001b2a1c006c291001b002c006ca81001b0e74006c259001b07a4006c4ad001b041c006c451001b114c0ee400994f600263dc800995020026004800d914a003654b800d80160036000800d84ce00360ce800d91420036546800d881e0036255800d88a200361ba800d900a00361a8800d9e3e0036449800d9136003623c800d801a00465488011950a00467978011950e00466d7801192fe004600a801189ae00461ce80118fd6004616a80119a9a00460818011820200461538011852e0046604801180c600461ad80118be2004654d80118d42004635580118d8600460e2801181fa0046346801194f200461ec80118152004610f80118cae00460a28011832200463df801186c6004661a8010802b2a0400aca85002b2a4400ac001002b2a1c00ac97f002b002400ac8a5002b002c00aca97002b099c00ac19d002b228400aca8d002b103c00ac4ab002b0dd400ac805002b0d4400ac893002b226c00ac015003f04b400fc0eb003f074400fc2a7003f0a4400fc297003f018c00fc35b003f126400fc6a1003f07bc00fc1c5003f0fbc00fc68d003f026c00fc3d9003f142c0544015950a005632680158c5a005623c8015981200560638015829a00565408015952200560008015950e00564bf80159b5e00560048015914a005654b8015801600561338015833a00564508015951a0056207801589560056229801588a200561ba8015900a005670180159e3e005644d8015801a00566bb80159e5e005618680159a6a005667080158f7e005661a801582be00560b8801582b200566a28015845a005600a801f852e007e076801f8c3e007e230801f9146007e16a801f9a9a007e75d801f8a36007e77e801f888e007e481801f8fae007e25c801f94b2007e43d801f891a007e0e3801f8b26007e3d3801f80b2007e66a801f88ea00ea00ac001002b2a0400ac009002b228400aca8d002b003400ac8a5002b2a5c00ac00b002b099c00ac19d002b103c00ac4ab002b0dd400ac22d002b2a3c00ac025002b38d400aca91002b2a1400aca87002b25fc00ac7bf002b338400ac453002b201400ac893002b226c00ac479002b2a6c00ac895002b10dc00ac1c5002b129c00ac003002b0f6400ac047002b15d400ac041002b0bbc00ac3fd002b0eb400ac1c1002b029400ac01f002b1fac00ac2d5002b03fc00ac657002b040400ac293002b086c00ac465002b0054013c0ef004f0ca4013c4cf004f1b14013c05d0751)))) (q (q (ReplayFast.packedGroup 6 0x5e4318017882a005e4838017825e005e2dd80178a96005e2538017824216ca003c013000f2a04003c001000f0034003ca97000f1134003c00b000f29fc003c97f000f2074003c4b3000f0d44003c393000f0ef4003c071000f29ec003c765000f29e4003c7b9000f2a1c003c239000f0a84003c017000f027c003c0a1000f025c003c1c1000f001c00cc2290033051400cc7af00332a1400cc3b10033038400cc1410033131400cca9b00331c2400cc285003316ec00cca4100331b7c00cc56f0033159c00cc10906d5001e54080078002001e0068007952e001e226800794fe001e3b2800794f2001e005800792fe001e40e800780e2001e1c98007877a001e00980078f72001e11c8007802e001e04b8007813e001e54380078542001e259800786a2001e0f780078416001e11b80078822001e2dd8007808e001e0c5800780a2001e0538007800e00661008019840e0066109801984921f52003c237000f2a0c003c26f000f13dc003c019000f053c003c6b1000f2a3c003c007003710940b340179502005e22680178712005e3a58017828a005e0128017950a005e0a080178f7e03ca009c0010027002c009ca7f00272a04009c00d00272a5c009c44d002725fc009c81d00270e4c009c3bd002701c4009ca7b00271d94009ca7900271c44009c0650027027c009c09700270704009c013002f087c2dd4013950e004e5408013889a004e0098017951e2332009c431002713dc009c4c500271e94542400f8cd2003e2d28024801b0034007ca7f001f2a44007c721001f1ee4007ca87001f2a44007c001001f29ec007c00d001f29fc007c8a5001f2544007ca81001f004c007c01b001f0994007c231001f095c007c2b1001f28e4007ca83001f003c00bc22d151d003e53f800f92a2003e2f5800f832e003e53c800f93ca003e54d800f86a2003e540800f8cea003e327800f8016003e3bc800f80d2003e3be800f8ed2003e3b9800f8d0e003e2da800f87e6003e4bf800f8ec2003e089800f8256003e0a1800f801e005e25e8017950a005e31b801787ce005e00b80ba80371ee400dca870037004c00dc1010037003400dca7f00372a4400dc951003729ec00dca810037000400dc8a500370c3c00dc6750037193c00dc00b0037088400dc3350037051400dc04d0037042c00dc3ff003716fc00dc5d3003729e400dca8d0037012400dc22d003725fc00dc14300372a3c00dc47b0037144c00dc113003701a400dc2df0037043400dc717003700b400dc345003700e400dc01d0037006c00fca83003f007c010c7bf00432a3c010c97f004329e4010c8a500432544010c3e7004309b4010c27d0043292c010ca1700430084013c351001d007e542801f8402007e102801f81a2007e00f80278f5a03a200fca85003f021c00fc0170199006e540801b94fe006e548801b92a2006e327801b861e006e19a801b83d2006e54287ae802f186400bc6210a11004e3dc8013950e004e006801394fe004e548801392a2004e53d80139502004e0008013914a004e33a80138c9e004e0098017951e005e3bc8017802e006e132801b84ae006e2f5801b9506006e3be801b832e006e2da801b94f2006e31b83c2802f2a3c00bca7f002f254400bca81002f0c3c00bc00b002f08e400bc221002f0cd400bc145002f042c00bca79002f01a400bc3c3002f03dc00bc26d002f1eb454240139522004e42f80139302144a006ca91001b002c006ca81001b0004006ca7b001b2294006c97f001b1ee4006c7af001b2a14006c00d002712f4009ca9b00270d2c009c0330027098c009c0270027004c00bc4d7002f104c00bc39d002f0a9c00bc44f002f0a6400bc9a9002f26ac00bc8e10061004e54080138002004e017801394f6004e4bf8013804e004e3d78013950a004e0068013897a004e54d80138066004e13180138eca004e53c8013867a004e00d8013951a004e00b801383a2004a00bc00b002f2a0400bc001002f00bc00bca7b002f25fc00bc7b9002f1ebc00bca85002f003400bc4bd002f2a6c00bc033002f098c00bc765002f29e400bc027002f0b5400bc013002f09bc3e3400d94f60036452800d800200361de800d80160036540800d92fe0036017800d89ee0036019800d84c600363b2800d94f200363d7800d950a0036013800d8f72003600f800d93ca0036015800d85aa003600680178052005e1538017852e005e00b8035951a00d62fa803580c600d62188035806a00ee4e1803b920a00ee31e803b942e00ee4d880128057009c015c7b90057007c015ca7b00570004015ca81005725fc015c02f005700cc015c26300571d94015ca790057135c015c1d100570cf4015c01b00572a34015c02b00272794009c8a5002700a4009c013007717d401dc5e5007700d401dc6630077242c01dc9050077175c01dc9c30077219401dc5bb0077285c01dc4890077251c01dc5470077151401dc3cd00771c2401dca41021100ae546802b804e00ae00f802b93ca00ae53d802b914a00ae540802b92fe00ae017802b806600ae131802b8eca00ae53c802b8f5e00ae542802b852e00ae014802b802e00ae2fa802b8bca00ae01a802b8cc600ae482802b83c200ae2eb802b938600ae38b802b8b7600ae50b802b903600ae244802b808e00ae4a3802b8a8e00ae170802b8a8a) (ReplayFast.packedGroup 6 0x5e05280178376005e53c801785be005e1f38017919e005e15980178346005e024831c802b2a143d740138afe004e4aa85be802307cc008c03700232a14008c025002301ac008c7ad01dd003e540800f8002003e006800f952e003e226800f8016003e255800f8012003e275800f866a003e1c4800f92fe003e001800f8e42003e3bd800f833a003e1de800f80e2003e259800f83da003e234800f83d2003e542800f804a003e008800f8382003e007801394f2004e0a18013803a071a007c06b001f003c009c5a300272a3c009c0ef00270064009c0890027008c0e34011872200462478a8c80132a04004c00100130034004ca9700131134004c581001329e4004c00b001312ac004c19d00130ef4004c4b30013000c004c0090023135c008c72900230b54008ca87002329ec008c57500231954008c85f002326ac008ca8f00231d3c3cd4009950200260008009801a002654b8009889a00261c48009866a00262c0800994f2002600580098956002603880098006002653d80098aea00260ce8009800200261de8009950200260068009952e002622680098016002609f80098f0200264aa8009951a00261c880098caa002642f8009951e0026037800988620026077800989ee002601b8384800f000c003ca81000f0004003c00d000f2a5c003c44d000f001c004c1830013103c004c38900132a34004ca7b0013228411f40078006001e54080078002001e0068007952e001e22680078016001e1c980078332001e0018007876a001e548800794f6001e54080078002001e0068007952e001e22680078e22001e00180078712001e0bf800789d6001e19a80078016001e03880078966001e3b2800794f2001e3dc800785aa001e11b8007802a001e5418007800a0042001ca8100070004001c00d00072a5c001c44d000729fc001c765000729e4001ca7b0007000c003c09f000f001c004c40f00132a34004c8a1001315dc2dd40079502001e0018007812e001e0508007813e001e003800989ae002653d8009800200260068009952e0026226800994fe00263b2800994f20026005800987260026259800980e2002600b8009838200261148009875e0026004801388ca004e00c8013951e004e0a78a908013029c004c6570b75000e53d80039502000e0008003801a000e54b8003889a000e53f80038016000e0098003950e000e26e80038006002619f8009920a2932001ca910007004c001ca870007002c001c0070007135c001c2d500070a84001ca7b00072a04001c00100070034001ca9700071134001c335000707bc001c4b300070d44001c23700071044001c4ab000701c4001ca7f00071374001c38900071d94001ca7900070ef4001c00900072a34001c3910007000c00dc1c10037006c00ec0190079006e1a8801b826a006e26b801b88ca006e0b3801b88be006e32b801b9536006e2dd801b8b8e006e03f801b848e006e4d5860280072a5c001c44d000712cc001c23700070a84001c1ef00070d44001c41100071374001c4d7000729e4001c003003707cc00dca850037007400dc01b007900761a5801d87b60076276801d8a0a00764d5801d95360076482801d86be231a00dc351003704d400dc44d003713dc00dc4250037119400dc1670037117c00dc65700371af400dc5d70b75002654b8009889a002625980098012006e54d801b88be006e282801b88ca006e27b801b884a1a9a009cb1b000f2a44003ca7b000f2a04003c001000f0034003ca97000f1134003ca7f000f1d94003ca79000f002c003c97f000f2074003c393000f12cc003c071000f0ef4003c0070027004c00dc09f0037028400dc0970037070400dc01b003b2a1c00ec01d003f08a400fc01f00431314010c14f004313dc010ca8f00431094010c4650043029c010c5bb0043195c010c2b500431ebc144401f950a1eba00ec09f003b082c00eca7f003b2a5c00ec44d003b207400ec393003b053c00eca97003b113400ec4b3003b29fc00ec393003b29e400eca8f003b16ec00ec047003b15dc00ec18b003b2a3400ec051003b029c00ec387003b00640e3401b9502006e009801b8142006e005801b8002006e006801b952e006e226801b94fe006e4bf801b903a006e038801b812e006e0e0801b800e006e06a801b94f6006e1c9801b8eca006e53c801b8066006e15d801b8592006e00b801b8f42006e3f18a84803310942604017813e005e1058017819616ea009ca8100270004009c00d00272a5c009c44d0027002c009ca7f002725fc009c81d002729ec009c013002f0e4c00bc3bd002f01c400bc4b3002f1d9400bc389002f0cd400bc4eb002f1ee400bc015002f005c00cc0c30033131400cc7bf0033053c00cc4f7003303bc00cca8f0033109400cc3370033119400cc3a90033293400cc45f0033242c00cc8f11535005e54287ae802b2a1c00aca81002b04d400ac001002b002c00ac00d002b2a5c00ac44d002b25fc00ac81d002b0e4c00ac3bd002b29e400ac017002b2a1400ac1f3002b070400ac2c3002b078400aca8d002b15dc00ac863002b002400ac5bb002b241c00aca9b002b171c00ac297002b12f400ac01506dd005e5438017828a005e54b8017903a005e1c9801794f2005e3d68017804a005e035801781de005e01b80178586005e54680178aee)) (q (ReplayFast.packedGroup 3 0x25fc247400f884a0c92004c00100130014004c2fd00130edc004c22d151d00165488005950200160008005801a001654b8005889a00160058005895600160ce8005800600160cc8005801600165408005800200160068005952e0016226800592fe001600180058e4200163bd8005895600160ce8005877a0016259800580e2001600380058712001619a800589d60016004800594f600160078005950600160098005951a00161c88005802200160e08005802a0016002801794f6005e0098017951a005e0ce8017877a005e1a880178186005e2628017829e005e27b8017951e005e04980178032005e0e3801788be) (q (ReplayFast.packedGroup 2 0x1c000c0010013026c004ca7900131e3c53d40018012000600280018006000654080018002002e006800b952e002e226800b8016003e1c4800f89d6003e048800f801e004600880138f5e2a12007c2fd001f1d44007c00f0027100c36c400f801e071a008c4f70023130c008c1c700231bbc008ca910023) (ReplayFast.packedGroup 1 0x7bf00031ef4000ca7d00032a04000c00d00032a5c000c001000709940ea40018006000600080058e422a42000ca8100030014000c2fd0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12000000200000000210020010000000000010001000000001000000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000200000000210020010000000000010001000000001000000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12000000200000000210020010000000000010001000000001000000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 60, 96, 112, 160, 173, 184, 189, 225, 253, 256] 0x12000000200000000210020010000000000010001000000001000000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
