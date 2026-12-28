import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1b432845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1161ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x11518f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x10d1bf)) (.fork (leaf 0xf21a433829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x11e23445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x103153) (leaf 0x85)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a815) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c69893)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a632c61883)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16228448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1b435863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x132834))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744a88d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235462895)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc7c881)) (.fork (leaf 0x1822c456831) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b4558a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x118a2f)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x4f01e)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce19431843) (leaf 0xde19c27847)) (.fork (leaf 0x1101b9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121892))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11518d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x114197) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xf61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6b056)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35462895)) (.fork (leaf 0x19224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47c881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc31853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10f1c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x10d18f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b45588d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1942682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1141bf)) (.fork (leaf 0x1d21a433849) (leaf 0x11a804))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x87)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be3446784f)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128820))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10f18d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084)) (.fork (leaf 0x10d1b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce39471863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1ac3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec598ab) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b448831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1151cb)) (.fork (leaf 0x1e61d439853) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x10d1e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1da2b45588d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619431843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca31461845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c631461883)) (.fork (leaf 0xde1ac3182b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744680d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1131a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x19226444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238460881)) (.fork (leaf 0x1101b1) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x11218f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1101bf)) (.fork (leaf 0x1d21e434867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623445883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xba15426845)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10e18d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45288d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc35867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c48821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a228448889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf61bc3686b) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x1e62d459893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x18628c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c456891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61d439863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5602c)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x111195) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35469895)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x102175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639471863)) (.fork (leaf 0x115197) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219431845) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1da2b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x13625449883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac3184b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35462855)) (.fork (leaf 0x15226444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e460881)) (.fork (leaf 0x10e1b1) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1111c5)) (.fork (leaf 0x1da1b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x11018f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2c4568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc53837) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1161bf)) (.fork (leaf 0x1d21a433829) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x4e01c)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1942a845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c428831) (leaf 0x121812))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a626c49883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11218d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1b3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d197) (leaf 0x133836))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xf61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15224444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181cb)) (.fork (leaf 0x1e61d439833) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a25449815) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1111e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x5a034)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xce595242))) (.fork (.fork (leaf 0x101147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a625449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd219c32863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21a433849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35462855)) (.fork (leaf 0x1922a444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x11318f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10f1ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da394718a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeae18b831d04990e967f78ffe85830b0473043a38582397a1cdc2c11cb90e561608e5a87270b0472c4281850235ca1c8c2811ae10df61408d6e86ef0a046b64375850235aa0a8c1511ac90dae0a88d6286cb05446b0435f82a2357a1a7c1511ab90a961528d46869b0a946a2434b854a350a1a4c2a51a810d1e1528d3e868b002c69b4343856a337a1a0c2b519b90cfe15a8cda863f0ad466c431b854232f2156c2ad19590c661568caa855f0abc64f42b9855e3272143cc8f05720a1c6404313857231f2187cb450bc90c365a085c686172d142bb43079682158202dcb4300b5010e59f8042853b0a744388b5a86072b1c2df877a86032d74574889114790bde165846e85c324045ac42cd872e0e12161c10716910b0672a80011cad0afe6a486c91a950af60dd8b4c834f069c393402996aa0bd401482fc856f32d465b82b18b822d3a155c5e116b10a9669d825d1a7905466ac8d5b029f2d340a7815116a21b4c5ae429f9a922ea46a542859aea35dc141c18716990a066b382731ad1034630a80d116a503f66938d2519f22e9467d40f79a1e03dc688400b801634846878d1104fe002c15982b51a4203f46678cdf19e2002c15a82a11a4203f46918d071a1233e467d8ced19ba0af4666427f99c62e8467240fd9a22343c6628b93198d002e15f80fd056a33841598cd30562330c1568cb305060a04142829f054a09fc0058ffd1ff6310a005c00b18a109fe13f8c5e854b0a94634429f853e31da142c285190d0a061408c9685070aac65240fd856a0acc15082ad055e33d467b8ce319ca337c6678cd1198a331c65f8cad193e03f4143828318fe320463d8c6f023631b207ecc8f1912322c07e82b6857f0ad415982a11a16343467c8cfb057633c466f8cd1057b32f465a8b8f196d0aee67d8cf919c62e6c67242b9857231ac12a8c6c85730a0c63742b78cbe2d2215accd504c6335a159c2a105623302150c2b3056a0a8414382831922324c6458c7f190231ec637810118d90ad61578ca085670ab465742b185620abc1558ca285630ab465842af9932000c64d42ad994e095c65442ab85020a8464a4281850a0a046424285853e0a1463a429f854a0a7c63342a5854a0aac7fd8ff918810aae0058c4e854b09fc62e42a185020a1c6414281850a0a046394285853e0a14632429f853e0a847fc8ff7187d0a860058c4c853f09fc62d428785020a0c6384281850a0a046314285850a0a1c7fb8ff518790a1e0058c4a850b09fc62c42838502318414182851fe63fc461c42858016311a141c27f18a90a0614082831fea3fcc61d428380163122140cc5704ff2d0c629400b967e3112004c00917de002a13ec00917da002a13dc00917d6002a13bc00917d2002a13ac00917ba002a003c0091782002a002c00516fa001a139c00516f6001a131c00516f2001a001c00516ee001a000c00116ea000a12ec00116e6000a12bc00116e2000a12ac00116de000a128cb4516822da2126cb43167e2d9a124cb41168a2d92123cb3f16862d8a121cb2300150906580800a847b2a24005423b950a002a11cca81001508ce53e800a844b22a40034223914e001a110c8a5000d08764518006843722840034219913e001a101c89d000d080644d800683fb225c00341fb90ca000a0fbc861000507d642e800283e7216c00141f190b2000a0f7c85100150776426800a83b3212c00541d78de6001a0e9c6f1000d06e63778006836f1bb400341b58dd6001a0d7c6e9000d06b6373800683571b9400341a98dc6001a0d2c6e1000d068e3578002832b1ab400141938d56000a0c8c6a90005060e352800282ff17f400341778bf6001a0b9c5f9000d05be2fa800682d717c400341698bde001a0b3c5ed000d05962d3800282c7168400141618b3e000a0afc59b000505762cc800282b7165400341598b26001a0abc591000d05562c7800682a71634003414b8b16001a0a2c589000d04e62c38006826f161400341358b06001a099c553000504c62a88002825f153c001412d8a9a000a095c54b000504962a480028247151c001411b8a86000a080c541000503ee003853f000903ce003853d000903b6003853b000903a600385390009039e00385370009039600385350009038e00185330001038600185310001037e001852f00010376001852d0001036e001852b0001035e00185290001032e27f8008818f13f400440bd894e0022055c3bf001102a61618004814f0b0400240a5857e0012051c2bd0009028615d8004813f0ae4002409d856e001204dc2b500090266158800481230a0c000408f85020002044c27d0001021613d8000810709dc004407f82d2001203ec167000901ee0b2800480f3058c002407782c2001203ac15f000901ce0ad800480e30564002406f826e0002036c133000101ae055800480d30294002406781460012032c09f0009018e04e800480c3026c002405381320012025c07f0001012603e8000808f01ec000403b80ee0002019c075000100c60388000805b01bc002402b80da0012014c0690009009e0328004804b018c002402380c20012010c0270001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x24045ab42b396a2177c1f74271893e05c42384269962e158a132c26504d209c45a6426990722d22132cb5304ca09a45a8883d16910a960f681eb048d0a861d983b516920a7e2ef867085030d8c4b78b5682a32d6c23b840681ef109c5ae40f584aa155206ccb4f0ef230343ba400b853e169c1408151055a355c152831b056e002c15082b3056a34dc6928d3919c60aec07a8ce519c6349c6928cb5196e03643158b4681eb32f466880f719ca338c6938d25198a331c07a8651169103de66f8ccd19ba33cc68380f71a390ade15b8ced068a03f4681431b868a03f418d8d071a3e002c69c45a782fa360214fcd951b26169c6c1829f1b09169e1568d5306d60e441a6c17d1afd0ab61a685a7067e347c156831b1a11169e69a833f1a32343c6888d331a4e2e9c692433f855a341468182bb055f0a1c67442ad850e0adc6774287867e169c2d582ad055e169414345ab850a32ea2d3c599199516962d28b49191215d464545a59912016464545a39c8e001c72445a19d02001474144b196aa3a3c16b8e90877312c45a48f3f07723d02258cf3f09623d02244cb55091216845ad8f9314d23e52244cb4b1f2612247ca45a19f2611ec7ca4487890e3efc2b48fbc890f2d6c24343439fbe09f47f043419fce00247f4431b856e33cc1a185990566333a15bc341056e0a1418d42b78b323332142ccb5169e32dc15b83fd168d05f66ba817d1aea0a145a986fb1aed05f65a58d7702fa2d7a2cfcb591ce6224c73a4205840a2d422cecb4f158a166e36387708b33331404b8cc68b2f3494693869f0d3209420dfcec11daa3b5c7638ec91d762f5475941bb8ab21912039cb4d037601cc0df459584a2164e131824c8b23156c393458f96b6080c0fe8a148b1b23a447182030ae209422c4c8ed0b11162e3bb8b4e8a3b2d1c1cf83970a3a0f622c4c8f304a1161e0a780970f3608122c2c6010c060922192c32516a910f67bc843d1ef5160e5ad8a1b183a28722c0c94316ad15fe3b78b4e8afb0c9c190824c8aef2aac6158ab285ef2d7c24a82f68adb1c845a5428385061bec5a9456995b22d3a2b3cb490cea059c2b0c68104a1155e5aa82fd00522d6c2068407014e155a2afcac313be2ad22abc0790499154e44889628aa32d7c240817508cd153e3258b46845b2d4c0ef818d0a2e0984116454d816a2d2202cc0591699152e2198435049915265ab8949183a252a0b3cb490cea059c3384547928a2d5a2a2ca1716b510565ac8963082a25622a1c69b0d3a2db22a0ca51149a292c52782510d2a1a5c5b6453f9ef2294c7bd447b88f62d7a29ecb5f08da2f44233453b96a6099c0b682368a731ccc3978b6c8a6f1cc439b8b6c87ff24841ff453596a61bdc3af87fe8a672ba45768b5d07e62d42243cfbd1f7e121c5648b568a632d4c4198759100514be40c87fe8a5b25fc4bc82508a572eac0e0421f843e200a294cae902d6258a292c4251555148e4ae8b588a3b16ec5ab45139b62371a278cb5d0da213c2286cbf30cf5142e5ac8ae91232223c283c96317fa2572085c10b1691140e5af849509ad14064a68b5689ff2d7c27ec49709ad13ce4b18bff12c108be1178b5289e32d7457583df09df29046108a44836b06d45a5445183261142276c6f709cf1af435944e396be1192270c97716d9135e2328b5e89ab3e9c13b8fa8882b05ac20a44d396a6097c22c44d19ef23dec52c8a5b04a1123e5ac889115d2123a086cb4904d60432267c10d169113365ac89c107cd041e5a48b91020d13265578c1b15690aae1c38bd70705025e04b82ab1691131e7758efe898b3d2413a8f4a896f3f2425b44bf9692099c08344bb8f4e2d4225ccb530c262c4c401446188c23f4a25bc4611fa112362468b56896729345258b6c8963273c5ac41fb94862d720c8c1fb032112ae57586cf1479129e5878ae5106e2cb2252cb5d147e30dc52141b5837206d438e447d95d211f2250c6010b51126e3618250891f10944ac448d86ae2f1c1ac448b9ef210dc7bd44879f7a13947df447d9122256223ac97b16d911867e6827b1f9d117e3b0875f0491109648d842488bb200460d8806883f107c5a3416582ca092222dcb59137a258222ccb5303c6100a22ac17f12c911460c1871e884b246412441c5838a2d32210c173036a094220fc6451802190a20ec823169d106e0bb825083230644124441988122f1c205441796b22584617895a882b0894128423184622d4a1dfc3bf16ad103e5ae83df0601100e1168b52880307dc12443ff923e092204bc09716a2178c5ac43fd811a170c5ab43f596b6101c2068079086609321f9cb4d029a125c15e43cb85b20f2a1f8c9590402257a1f7cb5115da1e721f6c14d08450fae5638aac841f2d440a0820e87d32d644478958846f08dc5de823087cf2584611895e87cb06fc5a643e3958e2b2c1a943e1956630c455743df93da27bc12443dd96a614440f5818d04590f6e5ac833312b22ba21ecc649168d0f5e4db89bf16d90f3e4b483ce87ab26a44d28b6c87a70e741c283d186720cec12343bf877e25241e7c96d04a10f363268b4687970b4412343c996a213d404a8204878f043c088824c878b2ba45ac43c391fe240c124420b96a2083c5d6820a87830e745a343bf96ae251410d8948877b0eb41d8c331065a091a1d6c2d305990cd619b8335048d) (ReplayFast.packedGroup 6 0x3b6a371c37d1d5d0b0671282c08dc3389c16046df9bf6383a36ecdf91c1d1b6e6fd8e108017002c6df46d7801636f236acd15068d0a1e36a828719d51b566738d0086833f5c1a043919faa0d021b5cfd71fb50d367ea8fda816f02dc6d34313816e3692005c0b7001636a2156c3131b1902de36a834d07220dac05b82ad1aa91b561898d908da70c4c6c743419fb20d02230cfcb08c1121e7dd84868d973ee424345e39f6e178a35ecfb50bc512267c884888b333e3c24444c59f1616621d1cf8907450e6e79e839a872b3cec1ca43b99e7213141dc8f42898b13147a645c19d6a16862588ea086fb39c41be43779cde0dda1b2ce6d06c9167e734835e89630e4c25885a11cce167c73b45a18b423a12258c4b11d250b0671b82c0869338d41a4431f9c660c7a2d1ce2f06310e4e35b83930b4638b42e08e3c8b47168c72546b79c2e1ace70086b19bd61abe6ea86ad9b8a16966d783759b360d3e0be8d86868f34ac15c417d89aa05f41ba834f1a9a34a41a3417d82fa35e226acd13074b339c67e428598f60a121a1cc7905090d061d2834106863f921a0c3411fd90e961d284d506863f8a26ac3411fd5122626a8fa509123e6a26ac4d51f5d16662cc8fa309123e622ccc4d51f590e8e1d18fa109123e5a1d1c4d51f550e6e1cd83b91e8d0e6e2628f50872b0e541dc8f44872b13147a7437d86fa0e542cf8e7e872b1684746437d89623a6a1bbc37706fa167c73e437d8b423a2a1bbc4b11d310d961b283770b3e39ea1bbc5a11d110d962588e9686bf0d7c1b2859f1cf10d962d08e8686bf12c474a42c185820d7c2e08e4486bf168c729434987460d242e08e428693168c728431f87360c7c2e08e40863f168c7274319872a0c642e08e3e8633168c726431386260df405b8d5106c90c4e0be8d7c85730ae41bb835f0692353a15cc17d1af50a1618f8599050a0c6415c83130b4916be3658b4e8abb157401f8b468b533e7424c8f9e873f3cdc1cf8f3489ef272c5ac414789ea13dc2a98b5c827709740c081470275150e00088ad111a219a232c2570b5e16a2206cac516b62b2c5638465081902be12b80af012a020218dcac50635139e12e84e68a83292c52685430a8109d613a898113b91aae4de89cb139215341c544a795d22d745768aef07da2d42004c009094d1aa6132883e8d4f2b144f38aac85770aec5af4647968e191c5fb83cc8d4b2d3c3bc8bf90eed11462288b4a820f041c08543f187e22d6220cc41916b5117622e8b52815b098c056442388462d72351c775169d1a863bc8b4e8d3b1e8c5a84007800e215234dc72716950d4e1a98b568d2b0004433469194322d6a347ca3f16b91a165238b5c8cfb29045ae427b84f62c1233dca3d16b919e65228b5c81df03bc5a346458c8a2d1a33bc647168d19d64018b528ce71ffc5a9467192962d5a337c96116b1199e4ad8b588cc7258c5ac465f928e2d5a187c097061d19760a78b450da90a2600082888cb725245ab4407880e2d6a32ac25d02750d461a88b5686ab0d545ab435786ae2d5a1adc35b16ad0d661ac8b568ca3095c04040eb81d62d1a078c0f1168d0bd617a8b54805f095401741c183822d32179c2f316a90b1600282c4895310345ad4405880a2d6a204c40916b5102e2058b5a885710ac5ae442988522d7213bc277095106f60de8b4c836306c45a5446d88da2d7a326c46716bd11ae2358b5e88d311a45af464b84ba1aca104c20916a1081e1038b5084f3001c13c420d841a2d4217ec2fd16a90bee17d8b5488df11bc5af464994362d6a321ca1d16b519063918b4a8c7f1c745a5463b8e4a2d2a31ac71f169518c650f8b5a84fb09f458f462b92be2d6230ac95916b1180e4028b528c031dc45a745ff942a2d6a082c1051691040e0818b48846b08d45a94237846e2d4a2fec67716910f9e1f38b588bf7095c2d445f98cf62d222fbc671169117d633c8b488bc319cc5a44527900e2d4a21fc675169110e64008b5286971ff45a9433f8012149a157c439087e2daa01fc03f16a902de1a580b71a5e34c46938d2501fa0cfc05b8d2f01fa34946938d310d0e2d246888d1519fe0abc67180d119c90cfe5a381171a1e345467f82af04ff338c0628ce4816f178419f8d111a1e09fc19f8d0f0bea178405b82af1a02339c18f8599050a0c6415c85a5062631e45c18c7a8beb0cfc68785e1168e33ec67f80b7055d09fe67c8cff04fe0aba05bcce3016e33922f9cf150a5a3c5a2f8cb53103214d22f7c2dd05c6091a2f6c0cd0192091a2f5cb47102616fc1ec410982122d222f4c98113062db22f2cb5f08da2f4c23545a58b4a323219fc33f1a31121e2438fc28bc7121c7e045e1867e346a142c285197116662cc8cc88bb32d3c3d787748b9b0e745aa45cb9bfa1ecc6ff45c79e2a25bc78b45c587620e641c545c3800a09322e0ce3b04ca38e22dbce0b1c1a37f46ff8df1177e37a22d9c79d16a116ae1c18b9907190be617c8b54885b2bbc5748b5d054e10b22d3c8110ffd1266539849916b915d60a6842a8ac72d5417e8b8105f1155614c835288cb0a645ab405980b215d45a4442796be0fbe24b82ba856b2d6c18d84190569070e0e18b4c876b2b0455d8b6c868b16d42db85b116ae2d1c1cc80ea86372d6c5638acb16ae0a6420342bb88da2f3423242b792d6259c5b642b59562))) (q (ReplayFast.packedGroup 6 0x1d1c5a7444794a6111c5ae486d90222d3a433cb5b1586218643585448daf13dc4de82aa80170afc36b88671b2e16a4430800a90cf0c4c00545a983a2360a15fcd490b5235246a58867057e2d3a433c13f169516a65ad85af1a950d0e2d48b5e850b219c142855d0685219e5a58b550686010414247f18fe22d521cfc39f16a921961d48b4690c73f741a04861855a02da42fc0c10fad21765318a6104a114ee5a980b30a75216e69381171a4921661cc838e8c3b057c08d82488c332d2430c861d04911ee63dc8b5083fb086c0fe86628bef17f409b85f685630ac42df83588cef2fd433b450197ee140242bcb4904a215c42b34855969219fc2e985fc90a7125c238485191222922427c47b16b50a4e149884a909b2d3c41186bb02dd212e15382888753212c1d48b54909726d45ab468b81520d9c12646898d161a245b6484984ce2d22423c9df155d020604a80808fd72d4c12f87ea908b18543f2866302d60942421c5df0c2920fe7b9870b0f923dfc7c0848b1ed63dba3dacdab03b636b215ccdfd0f6a37fa143cd99072503f614380fd0571201611f8805169d20f67538eba8e5b36ac3968dac9077208c18148399ef2298c7bd41d19b5607446d648318bb60922283c50716b103de5ae80f7179210aa415cb4b0d821cb431d482792da175431548219ec23dba40fcdd31bb51ede0888b488d3b37f43db8dfe885f1a740d585b284232d74103842b0862152c217821116d520760ef81e1048d02b604980ac903706ac0eb84a4902f01340de481596ba3db424587031ee23dfc3e4480f95d213ec5ae47dd8fba2d62406c66302d6185235ac6b50c950ace57685df056606ac34e48078ae22d223d8c7ab0f6120163638b4a8253349c6928127025209320dbc1b70b1520064008b4890070a0c5a5480184ce040a3d8c7b116d91ffe7868f1e8ff72d7c16f87988fef0ecc5a447f19cc60a6c73247ed96a6099c3f5c18508050aa615482888fcb2d644428663044223a23eec7dd079e18aa3f1c26108b11f765ac8bff0bae1e9a3ebc3990709054e31a81530c751f567b187d39ee23dfa3e7c3b30b550a06140824c8f931c3426284610d7a0d3425b83908a7714ec5a947c78d8e18fa29dc23f0a751f163d78250892312445ae47c187122f3c1c247bd9bb637c2136c26d16bd1eee5af84970f35106e5ac8b490bbe18ac1f8841b0bf91246217849108551ee63d785d70d391e9e5ac83cf04a2221433147a58b6217ea3d1c545036e18c23d0cb490cfe17542fe47998f322d7a3cfc5db0bf51e765a385bf104619123cdcb5f030a135a3ccc1850f2b127c26b479384a2088c10c85fe89cb2b6c2728b5682df18040b7858a8f2323e447a8b6c8f1f2d1c33f85b907b11d8e5ad848116961b1c53486428a3b1d8c5a843c187820e7433f851c8f1b02ec05f8246853b1264234429b853a0a6c5ab478b8932127c46f478990da150a3c3cb5b0c861d5c0a581570c7d1e165aa8481007a0bd239bc4df0e6d1df60b884fc8ef30d2c60886748eef09b45a6417582ea091a3bacb470a821d5c2ad864689df13bc5ae477389fe2d3238ac6f90dee0922389c7130e2a15120bfc17702fe001a3b7c6f709cd0c365a385bb0cfe0f6210ec643043a1512046cb57011a0c323b6c9e113c609223b3c18502e22d2c40882830a4d1d9623b826c8ec7174c3d784bb8976303c34e472993c21ca23aec4e509be2ac23adc1df02751d5e5278a5104a11d060c2817116960a0c297408d811a1cf61588b468e77099412f86748a572d3429583e48e6f1394556473185a602fc38e472990d6150a136c64d176a11ba12cc25904da2daa393c82f101a1172392c28f05111c8e0f481e7048d00de5aa80370ad11c860e481cd049915a65aa8299090a0bd22aacb5709ca2b145ad8b5707620e5c2aa44e58ad213945ad471f93be119c23b8b5a8e3b00d40c4802e8e37185c2fd42e785ca0b9c123471993ce27a412447178e8a2d3a388cb55135a0ea45ab429d853a2d52387c47705ed1b6623b82cb08d503be5a38127011603ba36acef31e151ade7798f068d673b3477146b19d463ada2d1cea31d79167e2d1859e8d5f380c70c46ad9c06387a2e4c57b1bd917066eb8dec8b4f375c6f9437586ea371a0bec17d1b4516866c48da2896305f46ce43939b1236721afc3190b823b3a18cc3190b423ae218cc4b106320d7c1c98e6a896312c475243198b4e0c6435b8e308b4f16943598e1a8b4b16543588e048b2b15ec3578dee8af715ec3568dd88af70dd42d28dc886eb0d3c1ba8db2869f05f41a78d9e82fb0d1c0be8d8a817306145a981710316169c5a5408184ae02e404381e101010c9e19388f111f60c842ca44a1923616c412b87530bb61282278c0df01b613c2276c25d13d21d7c276456b909215aa290cafb10f5147e58c86d889d72c642bd44d5962e1cea244cb170b910eee58b8a6c80bf0eec02f432b8a420caa1d2c51f09d50a1e14386d485730a1c68a82b909aa34b21a3c287068e0e9468b44878912121a2ccc599090d1b2e24486ca8e1b1664365470b9eee3e12384cf751f091c167bb8f828e073dd47c147019eb63da237fcf5b1ecd1bf6798839a8df73c4c79246f59e223c92379cf131e451bc67888f228ddf3bac78046ed9dda3bfa375cec31db11ba67628ed88dcf3b0c76d46e59d8a) (q (ReplayFast.packedGroup 6 0x18144178683087d1e264f087888efb11dc5af477385061dca3bbc77d16bd1d8e23b87628ecb1ddc5af471b8e9616d438d47278e4e2d4a36cc6d916bd1c7616c871c8aeb2d7c16987648a2b2d7427a857489d3139427442dd85ba212a221c8f10afa23ec28a443d9ef23dec21e84428f5f1ebc5a94743916e2d322e7c7430b5a173c2fd47798ef22d4a483c7490d761bdc3254729920e1ca2387c70f16bd21d614d8b4110e916862d285a093af2ac428d8b5e82132d24049810892ab1d0c4aa426184c22d424eacae91569274e5638ab0939f2bb455849cd8e9a2ab24e5c6bb0c0113ce2798b58908f2404574884693872d3c2df88230b3926ee57483e0936f2d7c1e589b588ee19321cacf2d072900d65a3803501e126be2ae855901e126b65ac890115da18aa06ac0d5048d26a62ae82f4934f1afc32549a595aa09f24adcb4f12b618024aac5b512a903461d9838e818b03140688b4682172d240848b8702150e7e1cf84f893433a7c75349798a7e2d72191c32312f22daa4c3c98716b2171c5ab499b969204245c484ce89273c6c1dcc4931e520ee24cbc81912f5265640c8b468a6f36ac29b8dac823304643438b48897f2d2402b84be93272d1c1ec8bf10a9d264624b8b5c9313074c12849879e2a0d9c78b4983803a006c6938d25025204645a388a51691218e5ad8f5d1ec23dcc385870108c2218c25b86bd112f225c262498195a209f24bdc439183219ca4bccec7064a3b22191cec91d8e0c8c5aa49779d8e2f54764496f90e62d324b1c39716ad25865a9834b1806180a34cc1170d322d1a272c4e5169d257e3a185dd0f49257630685b10e8625524adcc130afd0b5e16b8b5492b30294126495796a2379c2e588159be2381a3eacb4719f62052217c3b70fa902b61e380ac8857108c04e842a88372d442fb842f0835244648889150491255648a85dd0bf50b1e14782c710950abe5ad8ac5113d045601a82f48227044c08a82af078d16de70685b71bce37c23d7c235172e100a2afcae90abd1a762ac80f485730ae434e82508887110c5b544539bfa1ebc6ff43e588ae114c1f246c988ee2d5209fc13f0d922d2a4a9cf1f1efe3cb47b88395129f0edc7b1494d97860d5a4a5c5bb04a1252624f86d8928f2d7424b8422928b2d7424b842a888b11145298b5c9287189c3128248927b040c5ca81049277025c30a493996a6189c4904935879e2d622d7cb5b0b5e17fa498c9bd0c290a6e14d8b5492572d5c1ad8b8d06a914be5a987150a5d248606e80d712422d4a2d9c8330b65245e48b8b5a924f2d6c56189df122d24961d582f88e7b204c2df864487fb0ff439e492390ba000c126492190221c54339491f8e9a2b1c55b48ed91da2d3248bc691181618c2487c75915d62ada486c74d169d242e563860091ff2d545ad82990aad223e44786948f6f2b1455b46298c2618a43db88f684132d441068b91041107065a681c1170e070a47cc29b10d60d4a47bcb4700720e9c07848f3874e2342477c28308d5154e4de855291bb23745a748ed809a09ac15e48eb8c3e2d22471c9df15d22ada3dbc6130c3e1edc5a348dd8e9a167246dc2c300c2040a09fc13f0b5e2d6a46cc50f0759059609881f702c9235e7598ed31d3e1ac246ac39906661f0220ec41d0b391d1e4628b5912262ac20f2c74703ca2d422b0c67f0ac10f8e56283e305322d6a468cb55053211dc17a48cb969210fc5fd85f49193044c08a8b6a907f2d2c23b8b5b0d8e29a431a481581fa0d1c42d8d0e8f930ec43eb465f8a2e2d7a179cb5505e62f3417d451584e60942280c5150c050d0e5ab85010cbd0afe15f8343107d0afe5ad83431ee61c2c44b87c8855b0afc6cc8b4d169636140e882ad1b4236d237ec34310291b4e1a187c88b330d0c2cc439f873e1bf21d1c34307450ee61cf83b88b4b0afc369459f8fe2167a1b2c7f106c90a1615f82850b4a387a1bbc7f106ed1b8e3f886e286270afc18948c7857e0ab20bec285057e05f205bc2bf016d0c6615f87f1050a0c622e4c2bf050a17222cac2bf050a16521afc285057e1fc41af8ee289630a1415f84b08e1b0a1415f85a51c310dd615f828506e90d3e15f8285069d0d1e15f8285068d03f615f828501f915ee15f82850af637ca380c3430e19121e1a184868d970d0c36544c58686131237fcf530e0113e67a986fe872b0e7c1ca439b873e3ccc1cd44939ea63d5a1dbcf531eb10cfe305860f049109be27c8493076e09bc284833e918b203c5ac47c396ba063e0a6820c831b06340c782468f7f16dc6e88dda8f5f1f0c3df825081b31ebc06c48c394e6135a460c90d121e092245fc49702920af245ecaeb108f2b0c42348b996961a6c605856c916f06f45da81c4864f3b1c1938ec8916b2d7c24f818909ad0c765aa831d00720bea1fec3fd169d0b5616782d5048d22ae3ac8aed155522a62eb8522914f2d5c1cc848c914b349c3438d2484ff338c672827f0c122d1a451c75713be13ba450c51707591ff65a9875916a614c44198c110ff9227e4ef87570c8522065ac82511102105244ec71910ce092244dcb53030a226612f8234912f3dfc7c0853f1eda3dba44ac86f04a1220e5a58559104618d243fcf7910ba3dea43dc285057e36641ba4877890205e43264827904e2d62439cb5f090205c4235487188c21af425b88628e8f) (ReplayFast.packedGroup 6 0x27de52a8a5716d921ee4728bf311d11bf637e8b588f6726f44fb476b91e2094237ec89116b227242ef8af513fd1af635e84b6837f1dac3d981be857f1ecc1be82bf0dfa28d2431c7b310c5031655c80c510f51b4e3d986d28d671dac3594285818a2ae414246ef8ed61bba263c76b098d05f6062817c8b93031455c85c88b2b031455c859489630314258470d818a2ae43864375818a2ae41ba40fd818a03f2289cab90a2515ee55c80c50af5002e55c800b1b9e3792230c7b308c112de3d984b695fb1dac7734afb9572373257ccab91b952bce3b58ee88a1b14342fe4af1939215cc46f4aef91221a12327c6050ac2193a572cb4907660e0a571c385173e0e32570c3b3019e0e0a56fc213040d1f163d687c4820b024c0824add87520bd256dc13f0c012b662f6838295ab2d2430289c90f42215a1afcb55073a1e1218ccab90ed6031418c86b30fee0d7a438c7b30d9621c2223c44704c62172569cab9018a12c428985a906e91ab6356831e95a32b144e64acf956230d434b4acd81522b2e03f824c959324244e947f792ee3aca3d9cb590f662d747e28af71f8d1ece7e284fb1f8d1dae76e876b1dba2d644828ede8ed72d5c1998ede8b6f37dc2db473789be139439b8c371561075e30c86050fee0aaa0dbc1d7036d17ae3d9821716a110863b585eb0c8a052c210465b96ae23f44d5865a957337040f28dc2954f2d7c240826c8f7f2d446f48df50f7d2a66060839d07092a2e1ce8a769513253c7b84a87915a22bc1244115874e0452541cb5b149e18c20bdc3a7150505465ad829902a105d60bd81748d5f1abc2cf40418aba01045a54a8585320bf2541c03905fd2a060c6864c94ff37f410a8dfe87130e2c5e9838894fb079460d8b530a3628ea53dcb530a2e28ea53cc3b3016a0e1a53bc3b3016a0e2a1a7c0c51692344442d834e946f120c234496396be143c2ba44398c2610e23eac24912221a521a3c91d122624044b1838a84ff03141a387d4818b338c672827f018a2d223a7cddd1be228da0f2c1e50e9e2d4a53ac8fd16b129ce3118ebe94df1d243a58248868f0d1c07e88a51a2110e640c843894db12042344a5d871a2e8c1c5467983f6308c33c42f9830206241e84027804e00ac17c457d9d8e15f47644a59863e381c70e4a179d8e110c764407b80f6093209ec13d080d01a61a9806906b5151e5ab85bf0a8d0c7e50b831e8b3f285c2cf4349942e0d22370ca170dc10b0650b82c08633285c18c435f942e0d7a2a3cb57158e151a364c6c916bd27ae5a785bf13d5294e5a9825f080500be0668051005d292626d84dd0395291e5a985111475291610e81d704a1290e23c846a807700ec02482048ddb2b1c4808aae89c70b7c217c49f09c506fe7538ec1037e1b9477486ed1df61bc4786839f1e3e1c0c1ca842f0da50fae48483ea94832c4c4898aaa903f382c2db85cb103d111e2228447049928fe24184770b0528f65af848102f2193251dcb5311362e5c3f547359b561cd46d6496996b222144b484f294733b1c47d8ec8946f38246e885c0946b3d747b04a2d890611dc2ff4923888e248a4c4c153131218ea241c48316a91a3e5ae867b18661a3a515c015001e0f42513cac311c504fe09f8b4e944b2d3c2da87530c011e9e41387a6877f0efc5ab4a23800a0942491c4451245252e5ad815108ee01e603c84a8877f252c1df49d996ae25a44ec4a1f9626243a4a3cb5d029a251a50ec093133511962e8846494371d443a9824894331b4432544a396ba128c1f64697923a2aaa33fc4e509be2aca186cb470cfe2fc418642758d2e09d250bce2b049638a205bc0b71b32368250acb4f158a1802509c50f14230cbc3eb4a0f8bfe1a4e61985448d1b1a3434982509417145c06082aa9413177c2fb4a078132026c1ac42a38152028c1ac428985460a22502cb5508ee0a4417a43ed96ba13d41f6474f8e9e2d3a0e7c6170c3609220e5c1cf03962daa4ffcb590c2a309c33349fd89ee26f41c649f789ee27241c180cf169127c65aa8397053200a24f5cb4f158e208c3a889ca93cb0b2445f47e38fc62d4a4eec6051011276e48e83ac92e73c6c78e85c71e0a1ada494cb4b0ab624a223ac97308e9224e4498b58923b24745ac49d990de0d0a4a4cb59079e09444448662925304e445c48bf872e0e3233fc67f168d22de49485448cff16ec33f854e912b2d6c5618757113e249c3618894845f2d4c1178b9d04691fee5af85170ff51b7e567827a8db71b7c36d8dfd1bfe37d46f48bbf1bcd20a65ad8ac50a891fc65a78ac502dd1bfe06084f98c3219ca1dbc159028a17d2108c21116a10e6e1cd83b686cb0e6c27c431f863e0d92189c3131b7102de05b8dba876f0edc37f437d876e3d921bbc3770fe20df4758482586ee3ab2311c3771d55035606980d4834f15740d34609818a18245a444fb96b22be427d8b508c4303143118b48849718845a7882904962d1a310cb4b104a2d3a30cc0c50c422d22061c94316a6030c11882670c311e4e5a78b5b16961b1c534816f0c76162c0ad81b90f2502b600e80ac9147228c5ae489f913e2d6a44ec89d16b51556563855485270b6c196829290ef25245af474789ea1d1a41fc481107d203e3a686a68f872bb45a88ae9101e1f0a402c87716bd09160c088be847f08fc12288050c690ace1598b508d07)))) (q (q (ReplayFast.packedGroup 6 0x20cc293476f83122eaa325c07500fa0702205c64b0ede04fc2054bcb96a209ac58d4bc9850e2f1e2d48b3a978720b43014bc19f0e13124c9c143128916ee0ea874285d3156c3238157117103363ba85410b76264a064c057093e2b8c1d982ed05d20e0c18a8471019a03240428baa8f9f0b7c3e74bbf96b61b0c5288648977b176c30a4b738eae1d8a536c17114d903ae125881901d52c6e5a884f5029a08120c7cb5109ea063a50ec81114de19ca40ac815165109c62408270850f16841438768853f20cc14f488f87be223a039cb4900e62dca04fcb491636026404f8314821f2d240878a1c977329a423740f796ba050c21a80f68d6b1b3435a4bb18506135a5d7c49f116a2eac26b4a5594aa3de25b8cb490312060412385ed16e12b661d98ad8975b2d6c07680fb0d8626242ff4bab8302091a02ac0550e612ea63a68811173d2e9e4808b58974b2ac461b8aac97432d240878108973f19cc602860289f308ac27c46e79026184c33942b99d661bac3738ec71d9228e475f88f10c460ae45cece070691112628c8b5e823b349c692811d0891113e07e827f1a2226c467d44499306112422741fb8d0a303c0fd44eb89d60c2a362c0e70d8a2e0225dc4bb16a12b265898ac8893312645af434f968e33ec1a74b9b9daa1bba5ccc6af0b962d3a5cbcb4f0b92172c3574565930615925cacb6116b52e4e603860297230e74571495381760f4a1b5c36b16bd22661d888988dc31d6455742db85b61b82315c7450dd90dae1698a3c86830dac1a045238c56307c291427980b21e2a109c21304f11ab63818ef70da63c3c4a9459381620f4a227c5931a4d0a16356844f05092e3e0ba864c89a72d4c06a84d2971b0b4c5534b8b816a03425c4c8251d7d02be0f480ae970f17b406846718b7619c25c2c73f0f8a1a925c1c6270c4a250c3b6886b111d0d7e5aa82d306bd2e0639f87c50ef51ae635c864a96cb2d7c5aa82d316962d545b28aa716992dfe0dc83ce95df0b4c51e439196ba2ba4577434d869a0e42579c8ad15e62a1a4abc957165122a660f88a896fb03f41c94b7b9daa2be235bcf030d6d2de61978899872e2b8a0b6cb5302da22625bbcb3915fa28e435884530d5d2d962878b5e96c32d7457a88910d1d2cf67878f1e964707a44914af392862552337c96d0cdd248e5a8826b0791218e7bc89231ef51c2e1be88631ee2122c7bf870b16451b8619c884a86ef1b841bb42c185820dda371c6e10dc5118616086e286d711841b5434d88c20d32377caf30ddd2bee5798efc95f32bcc77d431386262bea05bc0b715f50d2671183488ed336dc57c44218ed21082540ca8116bd2b9630c8ae4962f2cf45a94b0d962e2d1a130c74d04c11a564f08694959b188458641d78c26075a08ac11516a9138e2718b5e815b006c05648b185ae22c2127c24b049d26c65b08b5284eb26c413a41a7827e069a122c24516991a0e3418b488eab1d544f186d10edd016e02c805a8e9f01ac566459f96ca167a0dfcde90f7e1d3c7108e1d069206fa5bac32f07321f024fbc9f71ef516ce5a885df0b652dce1e382c296e30254081498193662602386c70d0b3d112e164839d15162f6c53c44498896112412645658aca3de252aca551ef504165a4811902092dbe39f8808841b0814031820c96872d0c3a748899e063c2239ec45f144d0c7e19782cc850b0a1418f46798e7a2d1a2fec7570d0917de5a485df16ba2bd442a85fd0bee1d5c33c86850d9e22242b04b698d9e0f3a5b3c12b04911c76381871c8ce325b43384b659ba21c325b1c32f13c90ab61568af895fb3b4c57e4b618c0a20cc59e4b4584ca180a5a1c44f1c0d221e1cb838a8fa7349c08e8d248d1b349c692868d0251164e692811f0fa5113e2e58de8889b3de47bd84d1089e11342c9422396ba221c1118684968337f46ff8b05842a2c1259acb5d149e221c34242179bfa37fc2298217042a170a57fc37d1ee10c2e02c830a8ed73b1c7648a390ed5232e2b888ca8297052c32249779b0a2d2c5a68d9903a22cd246bcafd12ee235a111c22315fd2cfe7108348967b1cfc4098674967736d457c4b399da22bf2346c2730d192cde2b888e0966b0e4c28941bf8c460c7c0df42c5862e0b122b2c5651ef52cb676a86f115e60e7c77d87031e1a2cb2599c5131bb9178e28985c0896f178c25b4b319d523aea597ced115fa3bda596c9530da52cae00285969653387418f4b278a2637746f84b2599f22d1c5a48d0f114a1722591c4c510e11f4e0908b6a85f72d5417e8b8505f51c763e986d28acb1134227824c888f3de42238f7a81630144058871c89d713ac2b24b218d821a9258fc811169d2c76124871b8bb61c6a359c6b10d6528864378a20927b24f45a449cd958e273258dc3c7020d166e5a78ad70b352c666fe85eb1bfd09865a981e50e8a098420147919d8e1e447644b178ab61a0432347a796b227243d34adb872e23fa204c4a90812139456d4b1196a6033c3f648a996b225b4454495b8d8e256a3f1c0cf0fc52c3630986070fc62d220a5c14b07b12c1e1d489ab07092b96302861315c92c162f5824c944f24045134b0390aa215a580cb5b01ce03b4362889e95072d6c4378a828d2b21ac4468694877f27641df4aff840621ea56ecb5d0eae1a14277888715731b3c1284a5784c6094251acadd07b1) (q (ReplayFast.packedGroup 6 0x3ac60d8b47138503365a484a715da024406640eb80aa306c5ac80eb108e2d6c0448b5481d70b7c2248b1301d62d2453c839d16a903ae7b682df0892127c26b87fb17622d540448b5b04f627a44f381cf04820f0402a87fb1c260b7c224849f09ae05c46c1839d01d6343c07e8287118e02dc6f087bf167e3a7c019831d00161b6c1bb8fb116263e1c16d8bb108de22d40c083b11dde2d642e3808916b63d744f489e71e060aa479387cb1b320e4c1df8b4f037e20fc363823d0a26157431d85591b560bcc67d81d5062e04a456943c18bc211721dfcf7b088e27ec0a9424184822d3a13dcb5501120b7c1ce80eb0892127c26b8b5902e20aa45d8827a85b70b6c0448b5485b72d6c16d8b471836270a16dc2db16b602245aa42db8892015458982df093e135c0c08b59183600cc4238b5d10961e343e0839d16a909ee5a48b5b169e204436385cc80ab015458940cd96a209ac5b84055951e2a8c5508b0f161201545a483b305be1124019849f176211bc26b818105f22b643e78ae307060b6c5a3861916b220641d483c116ba2d1c13d80cd16aa279451f86c3077d0f065ad808916a90aa6241846e84f72d1c24f82e902e2135a02ac055168e181440c8a8f15462a545508c1b05be1124019849f17621fec23784d70a4e120c17c826510662d44154827b01122d52154cb5d09460b6c27a814d09ee2ebc01d838284f72d1c40c8605161a112424d83c116a901562fc8a8f15462a545878b0905be1124019849f17621fec23784d70e4e0be42d584f700aa20445a7405588ba099441984a30cbe0b7c17c85ab09ee209c0c0817109062d6402a878d0552141c4b3827b0d8e2d3a32fcb5b01122d5202ac05516a9128e5a882df16ba128c16d8893175e18540f48097163517e6224861905be127c26b818116aa015616f805507a517864088b4e87830f0441384f70719173631a8b4f16b62b5c2c18545043a21ac4c485d502de16f43ec87ef14de15fc08081730bf1163e5a786c10c7606e435245778b7e166a24dcb5b0eae190c541849a88bf220c124403385be00ca1f5c74d16260faa18ac74d05ef2b1c5d242eb95d215da148c5f5180a1782101c81905ed021640c89dc80672d641018901093e00cc5d88449050602145a48057032a16cc5a7419595da14cc1358b5081931d644e74085810a1d345a7408580661bdc37c828304062d645aa80850066127c2248bb0810b21dc0428b5a81472d740a68944810b24045618aad13ce08f45a7403396aa02140648291093e00cc5a38195010a2d545e2881901461d345a74291969209ac02b829107662dc443b4105867e1d0204cc1850131028e3028b9f0e82026628b8470810b06540198b5501922d64042819500660baa042c49f04062d6c0518099169209ac02b8b5d029a24041d98105094e02145b8853285ef0cfc339410596920ecc135805715862d1c40c849f156a2ac443989e913ce0cfc22f85591172191c082874303b60bbe0ea824c85d72d1c40c81ff0e9a2d3a0ffc7fb173d06560198b550112306c5a389c316b5027e132825f083500ce5aa80c904062d64480803315d2027c2d98b4e813f29f44238b5b011100ce5aa80c904062d64480849f073a01540198b49013e015c13583b305d624f404a80eb169e16cc25382f708d503ae2248b1314f100ce5ae8b5500662f140448b4f1752061428b8852811311242ba4033893e00cc5a78ba90cbe1e6a019cb5b15862d540648b5912020a6c24f844916260aec5368bb9030200cc3c680850112129c0ca85ab09ee209c5a788110d8e17fc0a9885c80671124589849f16aa11bc1778b5b177229b4561839d16b2240414d87c1070e022427b8baf006603ac5d68b4f0d8e17fc41481531526209c20a858f1311027e5a4826b00ae2d740a6849f016a0ecc49e809f062a0254042876f048e071c03e8077128a07fc09d45b38e9a274a2afc893094d028e480855e8133028c04c819484fb2c2455f827c85ef02143b7419596ba053421440c981922d641018b5115da1d645648b4e81932d641018b5115da1d644808b4f158e2ac422480c904062d445ac8b4f15da1d644808ac7156211240ca8b5b0aea2d52064cb4916aa03242ba8b5a85db2d1408140c98766127c45e8b5d05ee032426b82ed011206042f6838688372064302845c832b2d445ac85df04061d6457685b31066240424f88bd15862d745588aaf0892279c0ca87bb09ae073c0c0845d10322d1c20d85ab01121e342e68386883713dc1d9841a84070b7c10146938d2628b24aac18517261d9a1c7c78d073a0e3a101c50f0405254e13583f2842b18944aa420f969202540f4899b078e085410747498d4a18ec0a98b7e87af05c4521427b96b2054c31d894903a606e439582b704f62db21eac61f0481080e101896316a90f0e3a489ca84831cfc4198766847b0f0c58e420396b22d3c408829b093e2d6c5dc8ad70d8e17fc2a28c3316ba1dcc5aa8271175a054c1e7820303de2aa2101cb5b169e204410185bf0b361d32101c29b16b6127c5dc8b4f0d8e2b5c2ff854518662d743b9881116aa2d1c02a820308962d2400a808501120f4c2518a990c322eac5a8420385762ebc0c0895283df2d6447e863b047a054c5a78ad702de162c4c4885d048207bc101851516a213cc4df83d707aa2c2c4d24bab8e7e) (ReplayFast.packedGroup 6 0x2e945ae84fc917b22f45ab499393be27524c0c76f09fd25f64088b4e92eb2d3c3638a1b104628524adca1d16a5210e5ac8af5108509ce13985f28cc730d4555407b8386008c03d43c5878a198a4a6c2d70e411b2616b86c904d9251616b8aa716a924f65a98715143924ee1738a1290e70b7c439454d90462d3a035c0f31215019e0c98b6680a7019c029820680cb01ac0328206871313dc4e4854d071124e614d835285033c5c4c3828090cb21944c4490b9692158412885d50be923ce0b88b4a90bf145c42f48dd8e9a2b1455948c5969620644d4863491832d6c1fe808b0a96102245ec28f06a517662ec8b4e8853145c16f8ae085470a8c5038428851b2d5c1cc808706a50a2614682888bb316e42ec42dd851e0b72011c1c300460af245bc6190c260e2a439c39914ed21c60a782bc90cb2d6c3638ac50439213e58989131097032461a88aa90531d34407cac5155d1fbe5af818105751f665af847704d91f2e5a7874d169e1b1c40887f0815f021c05747c396b226f4574889112262032370caeb0dc11f061fe88dc8f6f1b1c562864284432d5423b8a848403080411088e08f63112423744bb96a21ec439f84ba8f6b3c3c37d839f0e061c041a086bd098a1ea67bf8f71129e0e543c0c8891e4109061208b4e8eef29a4427472196be120c326406180c22d6238bc97512fa2db2387c1e503c60f82145c28b05111c362808b288e172d644de84f28db326f423e46cb96ba09342a58992899f24ec26746c387fa21b430046a58e9a1eda334cb5b0532252a2a9c55316b1197e4e083e88caf242c5a745eb8bd62d3a2a1c6c7105107261ef824907fe150a0a0c1c9028118ee24f82cb10e505060a081c28bf72d6c23c813d827a2d6a2fccac50e322ada2f5c74d102216722abc0690aad06c609f86c70361178656285cd9226238a027cb4d02e2127c02743d7893e0f5a2ddc49710e506de0b781b704a102b62f580ac8af72d7c2888a3c86ab2d5c4a683548ac716945a68d991b422f22289cddb0f7e37dc40f4507969e208c4ad43d9968e16fc4d583d887070e0c2d58609168d0f5e00283d71695140613f85a51b422cec6ee857b16862d3a261c48116a912fe7bf8317898a0c5a251c3991715112e3a585fa85672d4441982b2888f20bc22e442d96b6039c52888a3034a1a42142c59505090fae6f4870c877f27dc7bc43a9939217544b2402f848e0b9c01743a195721ea208bcb5f092e11b2085c4f7012e195c5a480b5022e042a18bc6cb10e21af4224834c85df0e8443242ed9b5636b45a687b505dd01de04b8669020501d603f8075040d01c6038807703810a9e5aa839711a107be5748a40839b0794529871716a106564798b54809f0734027852a821f22444e488de821b0cbc34b40f785be075a066cf6d0e162d72030c4f707661e8202ac61901821172013c61f088d001616f81ef169e01540028ba7062900165a7874d000a015424f802701721b645aa40338e2a2ea2013cb5d169e1d34408800500aa00cc24f861901ee2d1c30285bf1692015c1d98b5508ee23bc066810f004e01842a5859b081103de30c8b5d169e07bc0028055093e0bb45a8814d16b224042d988c5094e03dc21582a7021a2d3c02a80050ff62ea4141849f0db22d52086cb4900ae0f1c08680950ede0652176c1ef169e2b1c02a8ba701922d62175c0930a950a1e12a83de841f0f7c17541ff87522b8a0f7cb5512c6001203cc079080d067e1ef8a18821f200417640cd9692015c25f8b45058501ce3098740800b01545ad8b4f10221b1c56b81ff1692043c3a68a2513862d1c18b89e70e2a2d6c5a7810f0e9a270c5a381ff1692015c56b8055093e0014241846b16aa02e414389e713d2250c54583b3123a2b3c0668b58800b2d6c5a7810f0e9a270c5a3881111ba16f456b86c7144a07fc5a4805700aa127c0f789df0e322d7410784f9077e09940cf81530c6a163c128811b000a0ecc05c8072877f1fec301420f8f321ddc1078672862f2d6c56b8b55050f1d341f58aad123a2a2a107c11b0c6907be45b8aac821f127c087850f1761043e5a78b5b102223742df8b470d8e1d343528ad7144a07fc5a480550066127c0f78483177211ac2b18b55077e130c27c85010312060418b844b127209944848719123e1e045a8820f021e091c5ac83ab085a01fc3e141ef969e1d340f7828687cb05042dd41ef96b62d3c56b86c71022127c0b784a316aa07bc24f887283df054c2c7825110de17fc6198b4f15ae05bc4c4822503dd067e132817108d6067c1f244a3969e20445ad859b0b7e2d1c0ff8b49093e143c3e782f909ad0a1e5ad8b4f15ae1b1c2a28b5510d608742c181ff1692204424f850f04e226240b78a6f11062d1c14384d683ff2d6c5a78ad70d8e204402a8a25094607fc37c86f70e2a230440741ff969e0154408874d03fd128e5a7881116b62b5c3638a25093e141c37c86f709462272283cb4f00aa2ea428887988947120c477444790662dba1e0c15309350efe2888798810b20cc3ac8084863b131c37842db94ce2602154c011002a2eba143c39d05f22e2a0e3c1710e42071a13dc78d070909062da859a83ab2044363863a837f2d6c3618a510b0504a62de8b8081d7160c10e898880ab03ac02a8c1b16b2211c5ad808916a903ae2248b5d01d61c3c5aa40eb96b6))) (q (q (ReplayFast.packedGroup 6 0x2cd224acb5f092a2b4a281cb5f05be140a570c5df13820fc256cc9c110852b4e16f84d6913f2a145ad822b044e2b4c44f8b5d14a22d5415d8499186a0e42569c89f044e08ac542856e913f08ac1138b4d16be125c15d8b548adf2d6c5ae8a5101da039c57489df11460e440d28b5f0ade227a55fc91517791b365a7874d0b150b1e1d882c68d731b3435c42bd829e016424c82bc957318c46068648850b37441424ab78ec62d52438c871134d170e38b8f1688a729fc2e18452950b2d5454282d316bd2ad624c846c9553260c3968b2b05d92a6623b88529517246c3cf4a2589ca137c19b456996aa0e9c01e85688a0328942804a858456089c2208b54936b0f7c4ea43c387862d3a220c9b516bd10ee1658b4d093e09c45d88b4a84832d3c4088240819b2d6478185c71e123c7c78d839507720e6c0664113822610ec22088c895070c845aa4a8181ae036c4d2ca87137a237a401c26b029a1d0a0d7c1af03721dea21fc9a51006135a039c18500e62d4a0b3c167087e05641284a778d8e22d2536c50f148129ae14d829916b61d5c4ef869094d31fdc59c400380061aba52bcebb025f2ce40978ec8885f0b2c21749779ba22d3c6f885a71bd2113c4bb40039632000a019c03316a512fe7b88705097d280e608863e8467237c11988e680a32d340c4805113ed268e5a489c9053d138e5af818509c5263e4808b58878309b45538777078124b65af847708dd1a4e3bb86928007172c2298b51000629fc12648af96be17bc26b465f96b2177c57a865e91172d4c0f28b1f139520063968a5705d91f5648989d483f707ec5ae47a98492222c3ea471196be143c169826c8e172d6444289fe8a47148c5ac46d38be6000c1404143969e2b1c2df86a280f701ec0a1824c8adf120c24c846c8abb2d641e7888511fa1c2a257c71915a10e0638c8ac5066d0d2e27284df01910266169809884630b4c54c410389020f2c36c40c389ca12bc5594077800a09c45a54041922626f406188af00822d545af82d313462c4c5a98b4d020604ac08085731692033c03b4103922626f40208b5f16aa030c45789a30a322c4c5a98b4d030a22443c582ba8083263c02040f580360c9a068cef71e1e1bec1cf87030f521b4a03bcb1316a6099c5af8185162a08c45a7824b107e09b2020c0d101862d5407a8b5f05a622444de891313be280c5ad804100b215cc5a68b490aea01dc1c0837316a209ac2ae810281a32d545af82d301a212645a6834b0a2e1e6a1a5cb4d15d2244c5a9834b0d4a2d3a1a5cb5516b6258c49640d196aa2d342b780d1069515be5ad8963125903465a688af16be145c3888891137a061406888df09c5034628b8b5505a622444de8ae9122601642b9856f1692200406780d081eb2d7c07a89bd11222d4c5aa812b12ca145c4578b4d0f161e6a4b2c2d316bd03d65aa88af16be1be45a58481169a05c40958891137a1e2c2f2404196aa030c45780f500822d4c5af82d315d2244c1538b57169a258c2d98b4e925b244c4ea8b4e8697244c5a98ae913be1a945a7407796aa0b4c5a98ae912261d641a58a6904ca2d243888b5508ee258c42580c909ca15d41c0837311b601dc47f892d12c929a65ad89df0d4a2d3a496c92d16ad15be4de8b5505a6280c28b88af122615bc5a681850f8629a423b848309022d6c5a587570f6e2d3a534cae9053a29a43f28391060206b41284a69969a214a400cb49019e0dbc40080970c29150e2a18b5a9407145c5aa871f030a2d324eacae913aa305c555412f96722ddc4788ec68187189c5a989bd16be145c5aa82d3115e22445a680db01ba189c5a98611168e046c0978125030a1e2c0618469169e092c41f49ad87721ade35b8f1c82ef2d241d485d502ee17d2454ca0313ce280445a45d796b2175c4b68aed120222a44d64a4387961f6245acb4b0e2a18d2171cb5f05c622d2520cb5f092e11b251fcb5f13a628d60028b4a89470be427f4405865e128a050c0a101521012004ca71001127c616989d293a32d5416989f0801327440044a2d96aa0b4c1534a25879a28760208b54806f2d5416c80368db305c442944fb89f62d7457b8b5882d705dc0b582908abb025c36c8b5880e3192c038840486270c4c6d580b7118e36146c18bb71b5911ee5ad847b14d5010e5a5855d00850c1e5a3803f060d0f061e08b4a885b10b45ae440b8dee102a142c285169d0ba61748b4a943323f45c14501946a2d1a1bac3750a01067e06d819e805f1dbc017470d86ea1c321ebc3d716bd163e2c78b4a8407080c5a94a15975a2d2a503cbaf16bd1b1607d86c4911f038444749fb97462bba436cb85169d0e264de83888f8321b43e047b78f6e2d6a255c4ab16b916ee2dd8b5e93ef254c5a6414182822d32154c2a916bd27765d48b5287cb0f945a6429f853e2d2220dc41b16a51b9e3738b5293a729b45af4271859609c2338c67116ad273e5c68b5e866f2acc6178aac815f0cdc057463b8c762d7a03bc26500ed0a461488b4892f725ec5a944f9889213e24e5cb9f16a51c6e481871a85030a0478a49bf96aa0e5c01b48eb8a1e0b4c5bc452581ba038c57485248033006400b82ec8037007c00d82ec884709944198204811f023c211481d96a620743f5473b84d623ac39d49a596be135c5d9846e805311dc014499b96be11dc54044fd96be) (ReplayFast.packedGroup 6 0x924422886b0f46143c30c8b070a8e2d3a13ecb4b124e1d5c494855b169a22e40ad827d16be143c265833b09460be41368afd078219ec470813f029e13dc32a84c105e200ba13ec383160e13dc44f853914ce09f2422cb5516b6258c5a647e596aa258c5a647d196be00345a386130c320cbc46c8b5488a32d7c2288aef16991e8e5af82d316a91a96352850f16bd1ae623b894b12491a965af800d168e0b7c5728a2b06760b7c5038b4c801b2d7c00686a508ee2d52352cb5516be143c169826d169914f61ce82d3070d0f4e24c8479169905d606e800102ea223c16b864c83070514422400d801a2d7c29e825d05ce143c0c1848304da2d320c1c00d16be1a94589853d04ba186449d8b5705ce2d6c4ef87f5154a1ae455187d116b222442878a2916aa0e741e98387070a003c27b8afd078a2d341e78aa70946060c0a944c3898609b20c1c1830d1d14f65af853d05a62d5229ecb59112228a43528aa30fca18540b1880d0a7a2c4c3e887f5151e2d6c4ef8b5f0a1e003430c8a1116ae2d541ce838514562bf422d886b0f4618c44408a6d02aa2d340ad8aa7117129b648f88e1140e2d3248fc139026a22e44e78b4c88b7073c1248b490262049422d88de8fcb1a945898b5f0c3213dc3f284c1073a2d523f2c2d316a914f63528b1316be186429e84f7162a0b4c5aa453d96be120c287800d163a28a43528aa316be2a3c5a68b5911222034241850f03022ad429e894d14da15bc3f2891e963b0b9c1368b4c962b13041ce8b54923f051412846a596b6277c5ac8a290d4a240448f8b4e95fb230c3b78b4c8d4b2d5c5ad8b5516be143c5ac8a290c322d3c3a685e113b61a9257bcb5b16aa2d5c14c832f0aad133e16184f7099d0fae5cc83ea89830e2c2608386801b2bf457b8011001a18645aa896507a52c2e16983d295fb095c31383df16b22bf45ab8901162628a448f8b4e95fb2bf412b862707be2d64489861f169202bc043800d00220cd45a78b51143e0e641f18b5495fb2d7c006801115ee18641de8b5495ef143c5af49738daa25ca577c48304d92b562a88b4a94532ba45ac49a796b6269c35f8a290c85205e287844906291de6132825f0ef1076e5a681db102d018e5a6825f03c606140314817969a09ac40b4acf96be125c4e94abd92022bb4264488f81c61094447403d807e00f431a4a4596b62b5c40046b78c06301c293447988f205c42f244019de21b5435b416182c210020a2c14511bd14765a8873f10661472294c4f716b2123c44884250a51235e14183f288d30a0c23444459ef23dec53084450c922d2c0e88b4c8c43235c59c402b892e1792012c0250056041a201c6210c26100a166c011001a0ec4166464f902616fc32746b196722bf43fb86b0907309443638ac50e3208723cacb5f01721e522f9c91b10950afe7b68f0d0df63c841cf8395057e253c1dc871d1e3620e42f94a4195d220a250bc2d316a9280e27284df099119065018640938b14b45ac499796be05c452041cb86c20d740e5447185a6143c238427989ee271452e41c5969a071413c81c293072d7c28789ce8cf32d4c30989968cef2d1c30986788a9f19dc2a74063969a2d445ae849700c51f8e5af82d30fc51a666938d2513061a6450b47c7890611dc2408b5b1696208c3e349bf96b612145ab8299027a0e5c4df83b10aad28de48085b2897f253c25f458388ea1d5a22dc39d059229e21d4ca450b050e964b683a88503025c22d405d874a0172139ca3716bd0276139828080c72d345ae851507da027403145c38b863c52540c101150124c65ac889112611a964ef86a4957311dc5af46e9873209ea372c6e50dd21fdc75f439384fe0e4a542cb5f09022902362c8130b7e2b5c3624a6996be12042354a4f8c461bac75f84c71659283e5bc8b54940b368459d49fb873a09ea214cab916b50b6648e8913085107be4ef81ee822b2d5416c81148ca3021c328490b958a1d1c5ae85e116b112f627d891d097a2b3a0b6c1e302d9238e4488b58913f224453888e090c3283c5ad480196b6278443047e796aa0e7450247e396be145c402402980522d5221bc7e316a5102e21b847708151f6e2d187da8fc337d470547db94d22dda3e6c12d16b116262c48b5a8c931cd440045af96be127c16589d28b1304fc2d78c350c9108ae40c8b4f14de1b1c2d8860082cf293c0b3422793be2d3c3e58ac516e5059e5288b02825b033c44f8a8516b608ac1138619169203045a389c90fc22d744ef8ae915de230c569839106022b543ed87cd0fce2bdc2c488e3025a2d343fd889f150a2d6c3f08b5d0456089c57788c311222d244e48b5f0c32059c4fd8b54825b242c0968425030606da2c4cb4901822d1c5a687fb113e2a145ad87e116ba2ba4115822715de230c5698ad5105e277c1c880091122272455e84b30b122a145ad87e116ba277c115822715de230c1c88abd01822d1c44f8ae915a62b545a4882f1496002444889c90baa11d4333458984a2162459b4af7969a227c5428b5b0fc22d74574822b044e2bbc4618ad31692272444884d716be1e2c2b8825116aa273c3e58b4a95df2d7c1698b548fc32d345af822b0f760b4c5aa4167969215c403d88e10fc21f340aa815b117101ee5a480e90ae2059c470406396a20534011818f1636018c03d4145828a23a2569cb5d13be)) (q (ReplayFast.packedGroup 6 0x28340a884a50ec62d2c0a782f5032e071240dcb4f158a1fc42c5881b04a112ae05c8b4e88432d542878b4d16a606145a8842109320aea210c0dd01c60ffc57588ad13da223425581fe85df0b4c1ce899083ff24945ac4143968e2d3c409874d0352050c5aa842105a607fa13ec0e101c60b5c0f8827d15c60bbc2a3497386ce1a52200c97308012646287827a92d720cc504496793be0aec4c88b5e92bf2d5c043835092ab062c5a64567969218142b3495385a62e42355c50f0d55252e24084708afb15f45aa456996aa0b4c2b448ab923222aa4a4cb9b0fee1bba3a0c6050e822d3249fc0bb0f911f465bd87d10fef1fdc75d45fb848e17ea3b4cb470c0a0c320a8c13f0d8e2d6c26f81508d572d7c17384fe81bf037c07087610405138e5af851709c509fe13f87691b320e4a1c3c4f70d562f6c1c3483996b2177c41c49379ba22d3c52c875f0b9637a42f14925937a060a487c58f02de09443ab8a2092072d2468788a5096123ce59d85a901f9227e21289d4911f178c2d485c08cdf2d642ea866e91172b0c1b3890e91032d7c24b87ee90e32d7c31d8a3490a31d9c26b41bb867e20640dd41d583aa2d2a422c0b70f7d20e65ac89c913fd20965ac89151261096e5a8825b15bd207e5af8481171d141e5a785bf15ae141a40ac2d7059626f40a241c7892e071a401cdf117391fe627d84f510511fce3a6850f08920e023f3ce9f16aa2dec3e883271d76006c53f8ea71666205207ec0fd0ed236645be44518b4e02dc36d84b508a11f962d380b70db61efc22847e193c621c20bec4c102f91f4676b8af88f533b5c57d46ef9dae1bba3d1ced515f51b9641286e48ecb209476046238c461b921a4ce0906911d7e7048b288e7b37dc70547339bea3832189c3131bc1002e189800a816f02dc6f045a7816e002a062c0c50b4d170606285c08b4303146ee427f84fe16822d2c27f0b4903f607e85a086eb120c24c846e850b0dd414246938d262d6a216c0ed08591c1e0c58954883b10745af427d950e09f2115c9bf16a901ee073807a81af035c11542c7802a0b1a251cbdb09451bde5218b5e8dbb2a1c3d442e985d22d1a23ec47d16a515de2bb8b4e80c7018c5a8447988f22d7a015c02b16bd0b9617287e682db05b45a946d790062d32352cae116b110be2178b5e8caf2b645ac455d81f61572320c9f116bd164e0f1888a88cb240c232450d8a1a2d222b1c0dd111d153e2a78b468a732d644e08abe89db0b4c2878592810b3a7c04244c39d3e021223ec60f1241113e23e8b58883b061438f87bb16b9102e5a5881114ed0b067098d9906262d446f3840b089e0b042b1841c88b7246c4af4451967e0b0220ec451167d021620e86e3010a361446380b71ba2377c1568512883b02146c288c7016e0ab422d4085810a36641894085801637446ef86db08c21b8c70a8e130a2602147098e1509da2d3a042c539098619040428b4d1b32195c5af85170df21d646d6872d0e6a1c1c20e85748caf2cec6d088c71b061f8a320cd1101fa158a29ccb511bd237d47058b4f08a62cec6cc8da1118e360c3f1441d969e2d6c20e87cb0b6220e2276c4c3169a11243f987f916be0b4c0c2808916b6206420e863d107e1932261ccfb04fe158a260c0fd0b4912d65a88de70b961f82229cb1900321cd4229419f8e7e037c37b86bb033d116e0058de10db511466f08df5103d102e6f38b5100161b7436d85cb1ba6377a1f5c64116950f065ac889107890e0e00288f286cf24045ac4025804a0932178cb390d620c9c00d859e83532d3c2df865682eb16541f541638a2e11244b0411585be29e2017c00d0c322d540178b5716be0b4c08a839d070a2d6448e8ae902c62d6c5aa8b4d0ae9058e4ef8ac3099104560068b470c16183c1ef802f16ae2d6457482e109922b1c5a7402f96be2d540068619075a0b4c5ac891d065a0cc436b8afd15d2224430a83c502c605d45aa861916b2224416986d7075a2474574861502c620341e2832d06622bf41558397001a045430c8b5516b20eb448e89df005d04565ad829908ee088408a8309077a23a446f825d0886049422d808b06ce0f7c44784c9140624fc1a84175968e18143078c0301ee2d241ef818311be132402c84e5126e05d4528839110a21b3c5a68b510ede254a0bacae916aa0b4c1cb8b5b137e0a6423b8b4b135212a42038a5b027e0e44428841103522ec434d402f95d200344148b4e801b2d7c30c800d168e184c0178b590fd21fd4287817516ae0cbc46c8b5484fb0b5c5074175944e2d6c5aa877d05a61d92017c02f0f462d7c2878b5f09862d32017c17504ba1e8c5af850f001a2d1c3028b491806183c3058b5914522d2c13e84b514560cec57e82f108a22d3450e802e84fb00345a3860b0c1e0f7c0ba875f16961ad43e88b5701c62d6448087a316be143c4488613180628a41c184f7078a20344a4855b07822d2c39e88b916122c3c13e43c196b62d544b18b4c85e31d7c1ef84ed081e21445ad840b16a909f63978733056d05d65ac87d116ae24043d18b5f0a1e1a94448800d168e182c30783df0c0a2d24601861314521864124800116aa21144358ac3068625b44b3896b0fca09f43e88b57001a2d1c307860b049221144358b5916aa2d7c287848105e20cec0ba42f196be00345a3860b0c1e1f445ab8b591202) (ReplayFast.packedGroup 6 0x8635784530b3d00265a689ed0002071403d804900122d240108009169207144758b5480432d5c435897316aa00842b785ec80432d5c1b389ed16aa25cc4b182d7158621ac5a8826b0a1e00045ac8ae90ade07ac2768b47068627641e78143085a26040a683c880130024010856316b100860108049169a143c16b826d16aa120401d8b4a8043002403d8b51038a2d34287800101ba03840718b5303d606140f1813b027e008416b894d04da2d5423b889d16ae0cbc018839714b90086004856316b1002603d8b51169a22342878001053607c44358b5516ae0b4c1cb802116aa0b4c0248b4d0a1e00240c28bb516a6089c2374009838a2d54169850f10d62d5c1978397071a13dc024807b16a22d344f680dd01c60024132825f16a600344be845d0ee62d6424785d50eae0e444614009838a2d54169850f10d62d5c1978397071a00240f9804900f603545748b5880432d2c0b88481053a0bd443d80e700f62d4400081c510d62d5c1978b5511b20b4c1cb829b09020bd4010872305f60c94287838d09ee07cc446816b169a05c45aa848108e2127428782d30db207144358b57065e0e5c1c6829b05f602ac1af8b47053a13dc43481f1009201ec5a889ed111a137426d8a49169e09643a68813032e06c440d416b89b201a427d880d0885039e5a981eb02da06843ad40d580b22d441f98b5505a6143c5ab832f072e0e3427b89ed111a2d64406875711460af41c8403b85a6143c113826c806303545a6804909ee00c400488d316aa258c01d40d58ac62d6204fcea90b4500ee4f6850f01ba038c5ac848f0baa1d5c48b863107222d2c241899680632b145a7400989ee2d54024807b16a22d344f6888d0a1e00240c081e7027609f409f88df03ee07c44a689630b1215145288a8d082900265aa81a50002143c5a6807b16a207ac27b8b5500920714446832f11d6236413c80d501ce2d540e288eb09ee2d1c341800905a601ec5a88b4d0a1e12644e9892d169600c4435897303f6249c45d876904ea26cc25940318a1e2d5416984f700022bf403d8b51169a143c5aa82d30932274c5a5854d125a071419788d9072e0124018849901d210fa018c17f0062027c1138468806300c44f6850f007612b428588f906ae0dd414240e791be07c41008b5512c62d1c16989ed0002039c16d84f702d6142a16dc7570d0a2a3448b42019696260a0d2cb570a1613dc06e80e30a522d344b18ac310d6012403d8b51038a27b4446850f0eae07ec493869104022d2c1288171150a06942524285977e27120bfcb4d00f6053c5aa81c511d60004169832f11b2143c24c89d31696039c02488a302d6142a074ca951536272a073cb510a1e26043b9814d09ea027c01d404980f637a45a881c51e4e14fc5a6850f1d66000407380e501d228e40bf84991f0e36640fd8b571de20cbc13e81eb04f22d1c67c85970b4a2d54169896313a623ac1cb88d9071a3d745a58d831692343c06a84f70e6a09fc2b88561050a384c2b38291016e1efc3f28b3f0b3e099404b86eb17123aa42638b7b1d762ce477b8f0f0f021bec1ca8365129e1c1474f86b308020ee47b08f731efe1314243834d096e0e8c7be8f6f1ed626040248b1a84fb126428787ef16a909e6197800105de2d520fdca710932143c000886b12e62d5416b89630fde274c5a5892703d607ec17782f9118507ee5a3854d168e00343ba8b0905b507ae5a9818509a5050e006850f0996050a0bfc17f05ae2d545a6896303e227b40f5848309022d2c2a18b4e83d7143c136417f838a2234287814509ee2d54169897316ae0cbc45f407b80f6038c06e842516b102ee2ec8adc80f72d3403d8b53030a2d541698aeb13da223428787d909fe02ec0f588c30e422c4433d8b49029e195409f886716ae0cbc1cb8279108502ee03d8b5316aa0b4c57581c5169a2234287800101aa0c7c5ab869509562d1c05d8b11169e132c13e40bb911a143c03d8b5316aa0b4c00081c515d6035418f8b5710722d2203dcb5505a62bac0e28b4d13da22342878001001a05fc3ac800d16aa0b4c57581c5169a27b4446850f000223ac1978397063e2d241c68009106613dc3e6807b0ede06044aa8171031224fc2938995169501ee1ff8b4705de02ec57e807b03f62d54169855083f72d2c3fe8b0909fe07ec56e8a4b149a10820bfcb5710d61a544458ac3161e2c243ec856f09562d1c1a185d3168e2b0c40c8927149615043ba86470bd21c4c416817e8ba72d2c4c1456f85a6143c0c0894d15aa143c3ec8543169d12ae3c6883909da2d22210c5d30d1214321ffcb49106600344f6888d0a1e059c210800d169220cc0b38aeb13da22343fe8a8f0fb213fc48b867d10d20ffa210cb4b09020a740fd885287ff1b3c58141c5969a223406e80e307fe07145a8856f084206145a9800d162612aa210c1c516a22d5416980e301ba0ffc5a689ed0a1e2d3c5628a1f09fe10822b7c50f03ca1d645888657169107165a681c50ade06144868b528adf07145488b59137a1f0c4468b5505a622b45a689ed0a1e15bc287800109321fbc269874d169d15be0a287570722214c55b8b4e838b2d640e28b5915d222345aa82d3115a038c06e83ff169a143c5478b1316a61f643dd879b030a15bc24c81fe838b17845a7419784962d3c5628b55028a237c02c83f31036))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd42fb84ef09321b3c033827305d6215a017cb55072e2d7407a881300b22d445af82d3062e1d3401784490a2e058c33a812b12aa18145a4826b16b20e04190402f96ba2d540c3831716be0b4c1cb881306461864302860f005e0eb416683df16b2234c46688cf065a0ccc1ed8ae907220c044da880d061e132441481ad0fea2c242f384e5006e105405283bb047211ea191cb55062e2d7c5ae82d301ea1d343b3871f030e2d641918b5915d22d545af82d30e3e0e5c571833310522d6c2ba4323969227242b887a10aea2d6c3ab827c81a308a40684317830e2d7c2878b55065e0eb41cb82d3071a13dc4758b4912c62d6c5ae85730eda15c430c80f516b21e843ab827c86172d6c56b886b122d010e0218b5e830f184c5aa8b5d01ea204c3a68b13097220240c3830b16b21f545af851705a61c7a185cb5d16b22d5417f896316b50c0e5ad816f05f50bfe3a68b130bc10bee3ab8ab685d721a421440f5804a1d32068c0f501a107ae5ab84df03d50b566f8824283270f7c0cf889e802b2d744da840f03261092009c01500260b5444c42b196b220dc417866b0cca105c23a82b104a10b3e21484e512710af630c812d0ce50ac64b884e0855b0b3c39242a78f6a03d477b4285848616846f8425b872e0b245c3425996ae0e9c04381c4848729642298936847b37a41568b5081eb3a7c07a42299d4e0b6a107cb331552168207ac0f514ae1cb42f140f59d3e2d5475d8a57167203d42f141f38ae608f2052c139026a15b201dcb5b16aa11dc169803a804b0294224802516be2d545ac826500b207cc5af850f014907ce562833713be27a44f38b5d067e125c05c82d314d211ac2998b4b0eee2ac4363891b042107ae5ab8b55053207ac110802900d225620a1cb33028502960128b5f014a05c44098955125206240c08bb516aa2d64107807305a622645a4857309421c640f9420f9696204c2bb8b5683e72d7c5aa82d3158a2d2c36388130aea2ee413e821d036d01ce5898072814b00945af8b5516b2099402c82d303e62d5405289ce83e72b144b38533057a0cdc41483e116ae1f7c1218b09123a0e5c571838d169213dc41788330cca2d441f98571026f2d745ac8059112215cc20b84250fc212641c88a4b0b05029609b802516aa07cc5aa8137004a02920f9c27516ba2d2c363896316be0b4c409826d0e4201140f98b59120107ce5ab8b79169215cc562869303e6083c06b876c841f2b1410e81b70ec507762d186b0814b09d45ae8b5916961b1c4b18b5f05a6204c3908045014a278c4f0833f04221e942ed8b4911d615dc5ab40a58d8e029209bcb55139e2d5413a8b5d16b222444de8025026e1f7c4cf81dd041d08465a5871508bd083e4b18b5f05a6204c15d826d093e23a4562879283bb2d7c5aa82d3118504de5aa8275004a2d745ac85e0817b2d7440685fc814f04dc12c40a5958a024e321821d036d011609c81350c7d010e24f8a3e804b2d7c74f8b551e062d646cc800b05f613046d088f306261b6c132881316b63d7c23b82ff089200940b88bb50452118c4aa818103121d0405c8b4b1b06384c5a4860f0c162df423089630a0a142404983970532274415383b1044226a445b83af0766010c5ad88130b7e083c5638901146e10245ae80c909f6129c209854b064a2d42021c55709ca28941ef8211123210940c883c3109a231434d8285037618b415881dd04760c2c0dc8043014a15e4128804509aa23c41958739017a0ca2049cb5516be01cc4b18fb10172182c307874116923c9c0b88b4b1f0e3a7c4098b571dde083c2e38383158e240451b8b5d1eda3acc06484fb09162d446f488450146053459f84350862188c53984c70de20e7c38183171efe3dc44a783951e3e3c345bd87e70afa0c8c360809304b60c0a012c2ff08922d7c5aa8b5b08ee2d64132881300b20b4c01589630a2e2d742998a3716ae0e5c1758449146e2d5c5aa82d316b60e5c11082990a2e11dc132847d068616c4305845b12362d445d2875d081a155c03c80a706f20db43cf802486872d545ad8b570532112423b89b507be2474512855685d72d2c19086730256068c115421196ba1394064875d16a213ec0a680a305d60842192c0930421068e39b8a2503461092190c4490a6628dc5ab8b5b16aa0a6423b860f0c1626d41ef891d144a155a17fcb5b16aa15d217dcd110cda343a16dc7650fa10ab66e887bd05590af629986ec855b24dc2298a5881a33bc4068428582722d2c38a85908503145c2ba427d96be2b143b1826c825f3a7c5aa8d111692360c5a58b39025e09e67638ec90d32172419088f10c9109d65af83ee848b09141e5403796b62d5414c80370bf5096609a83cc84030f2c55341fb93be23720fbc4b71f0e0e8a0f5cb570532137c1ad41c596ae0a6426f835283771a8436683fd07c506c64e389b9097506a670a87cd1c2506962e086af1d3e2d5435980f50631065e4f389ed16b62d7c5ae8ab912aa00aa0bfc0db01ba06ea0b6c6b314fe2c642be416b926a0a02012c8db0049050e6f8893682773c343798f1f073e0e5425f411785320bfa073ce13169a2d2c0e882ad166625dc49b40e396be0b7c15440d58e7e2d3a055c767022d01ee3b9841a80932d3c3a681a880132d340048b5b12c62d5201dcb5516b62d5c26f839715ed00c65ac89c91085) (q (ReplayFast.packedGroup 6 0x5c40c4876f169620443638593048a277c0c381bf16ae0cd4562816f0eae190c0c18b54848b2d2c363881116be028c047826d17722b141fb816f10ba190c550420196be04d402281e703d21aaa0dfcb4b0d8e2b5c0a981e5121d061e5dc82d116a904d609a806f16a220cc5af804503ca2d1c0c3818103121d9c30c8b0b16a9061e037818716ba14745a8857116be06fa0fcc3830ece0c8c5ab41bf96ba1d5c56289df15d62b7455b8ab4830f2d440378045026a20cc5af81e5168e061c0c081890ece18645858b54830f09d45aa4139978e09fa09ac06f008a07942b88573026a2d2c09c8b5d16b22d44419861f0eaa061a0b5ca2305d904e65a8806f16be0f5413a8b54826b2d545af8481072101be5a38b49026a02d40378b5f008a079c2768b54826b04d45ae8b5905fd04d609c8b55008a2d2c5af806f169207a4135805911ae2044122813504da0d0c41f4139808a01bc0f381e916aa2d7c100406f968e01145a48b5102722d5405a8b5f09da23ac169806f084e2d5c55381f916b904e65aa8b59037e04e40b58135068620445af827512aa20fc169826c837f2d7417f418384b21bda09ccb5f09021c4209ac139026a060a0b5cb5916be2d2c0b88b5504ea2d7417f41018ba216b422540e1898e08a4379839f0d5901165a38b5506be2b5c0708b5f12c60b4c080816b16961b1c022857316b21c6c3b681bf090609b20dfcb5911221c6c5f985730ae229140df849b14de07cc38a83cf0baa269c3334045968e2d541af80e102022d7c0b58b4b0d8e2044169896315ae2d244a982f90e4201145228343116a1d2c2da877083f32d2c363881103f22d7c169839d016a254c5ac838706760ce419e84a305f2224457a8afd0e4213cc347804516d107e637e8b4882d72d544e7410196be0b4c02c873112c62b5c5ae827511022b3c24b84a312aa061458582ef169611bc4a98619000220443638bb9107e2d24187891f02020994419895b14de063c58d8b510ee207e405185bd154221743db40e181c204e409a8b5502d60ca40b580e116aa2d7c0b88481154e2ad41dc8b5886532d2c40886c7008a22e45af8483050609b455a83b916b10ade15b86de82d7038409a813916aa2d740b581839696204445c828304e905ae5af8481132d03861af816b0e520e8c2b98a6f17e6060c5a88a7507762d2c4088b590e3607cc3b68715120e1ad41e784cd01c2199419443bb96aa2d7c1698aa687472d541d18b4b0d8e20445af83bb12aa2ed41a1863505a62ee21ddcb5507462d2c363881102d60d7c3948b5f07761c541a1863505a61c821ddcad70e9616d43b843a393062d520c1c35f02d61bf40b58b5f06be2d543948183169620445ac82150e2a0d0c41f82d304d9010e5af82cb0085060e1af816b07462d7c5aa85af090205c45ac88fd15ea22444de826d05ae2ad45b086cf030505ae5af835f16aa2d7413a849712aa05c40c28b4b07462d441f685150776224c5af8b5114ea05344408bcb12462d6404b816b079626f44ff8a6304fa2a5a1ddcb4906ad0e8e5af8b5504ea05c45a586c71022255424b83d5068618d41698bb886bf2d545ab83a306be2d7c4758806874325ac5a4435f96be0e8c09c813506be2d541d08b4b10221b1c02288b9090625543268ab516b20ee6448881487472d7c1d18b4b06be2d54169826d044d03466f4823d1d4e03421d1cb5513050e865af8b5505a62d7c5aa848104d90e465af82d304d9061e48885df15ea197c35281870f8a0e821afcb5516ba2d7c13a895502e22d2c408837516be2d545ae827502e22d2c363881116ae06244408335158a06144aa8497168e0e9c1c88b5516be2d7413a817106be2d2c4088955068620fc169826c872323ac1d682ef05a61d345a48619051e0ab41c68bb90d86149c5ac83590b16224c27b81d50cca06e4296841686eb04e409a88b886bf05c45a5818512aa0d5e58989dc8687040427583068643125c190432b95ea177441241879222061a194c25f0d6d001e405882d0f56001a191c61916e90c860b8894a862f0c5c00641d78592075a18bc0f5005e2d54187c2eb0e990c0635787da85d72d7c155c76704e908e657486ec835b0b7c15541878b9e09220b3c6af0fb63bda0b1c6b11ded053e3fa85250e29050e02c814f0e8500be5ae8b55005e2d5c0a18b59028f1d344808847062a2d6c04441438e9a00bc5aa898316ae258c5ad88130aee2d2a095cde9028503865ac83e7028e161a052c5a10b522cca01bc8450fca2cfc527402f96b2204c07a802f0e96182c5af80710ece2d545ae8037005e2d7c5aa82d301c2258c2878b5b154e2b1406b8b4a806f246c01b40718892145c33a403795d22d7c169871f10522d6c2ba402f96b22d740c3802f014a2bac5aa8b5f05a61cfc1cb80f5006e18143078b4907be18ac095844902c6030c3f9869712aa00545ad84990532088423b802900e201a44ac835a825718645ae8aeb16aa2d7c1d6833310522d6c2ba403796aa2d7c169802f0e7e2d7407a876702561c7c5af80f5005e1cfc3b38b5d030e02945758b5505a60e5c409803716aa15d201bcb5b105224741c28ae313fa04b401b85268257112428b8b16814b2d545af82d3005e1cfc1cb818701ea204c197896311d6143c46c838d0c3213dc3b387cd0a4e2d6401bcb5d16b6059c095876d10aa) (ReplayFast.packedGroup 6 0x177c4e489a30742143402386330c6e18e4362864f079e0812187cb51169220cc5ac8b130a320b4c18786190c2e186c1d68a1106662bb41c1c719105104a61c18b5481e703cc0944383816a216c5ae84971eda2c4c793851916a21cfc5ac82d3010a02c44a9853d1e0613dc18b8fb115da2b1409c8089123a3e1c5578b4b1b063d744f389e9083a259c40886c717722ec44638e13030207a40a983bd1a222d5c77780fd0b8e175c3ee80b710fe1cb436284b51b3233ec59f870d02750c5e16984a2808b0c5c022437f80d2152a1bacaed122617e21b8cb9701c109a65a8814d164502b64e0833c80a72d440298065015908263bb846a83b323b4325824c819b2d5c7778ef7019901fe5ae8b4b1022125c14182090c26189431384f5029a10ac28a86c716aa2d643a68ac512261c1c2fc8ae700fe1c8c3668001030e076445a81530d520c1c1348840841302e43a6407f83022d2c141826b09ea053424b8923041208341e5807f177209340ed81d486bf06145a5828306ad0d162ee8614859f0b3c32142a78f062b142c5423d9bd23bc47598e9f1ba208f47538229054d069639681a4867b2d2430f829e86531d5457940d781ae09b2191c15b0c7d035e4088ac501ae0bc638a879285df112428781fa85930b2444342dd96a2379c2e5880285ab259418f42d1968e26ac33b42bf90ca1d8a159c8e1184a2392157c153055d0ac60a9890e838f01340e342ad8e6e23fa13ec6f90d39026623b8098815b02b4366427b805e011a02cc05907e509662cf80e0844b11dc015413988921902052c5a51b4204e425880a505a90816437858082d71cb439a816a83e71e8c3fb87a8837b349c34f8d2482771b9410084c7027506ce13f8036826f178c35780e19d523aec310401f90162f0a00ec01f003a15f2048c0f301f61daa023ccfb026e2d7c0b88d83008a011c5ac80e11b320e4c3a68955030a2d2c40889cb153a0acc6878f87185e2d1c4c78b5701220e6479387c11de20dd413f8e13176a060448e8fb10b4a01645aa8e9f010a0b4c1d685ab04f6015427b8575051e099441986590cca3d741ac8b511bd221146938b3f0b423c0c3118df1098e090c11481b319f6360c6cc8393169609fc2d08df104863a9c1698b5d057e0b740a68f091d6606f45dc8ef71d7620ac17841b38ae6224424786670d6a14b2070c047168e2d7c048891d1692254c5aa409192262d62023c259026e01145af874d008e279c4f481cf0ece19ac0c2895502e22d2c4ee8a93168e06645ac86650c2a224c0c4818116aa0b4c0f98b5707620ab43744047844a01145ac819d16ba1fe4414813716be06144aa8171169609644ee8b09168e06640a68f6d1e4e20441ba8bb51f0e3ec467d8b55073a0b4c13e818512aa05c45a589dd16aa02247ae8e9f15da06245da8181158a1d341d88b571dde171c04881711b062d2c0028d9907263acc13f81851c2616943f28845167e188c6f482b31a1e255440883750d8e011c0258205084606cc3b387711b56194c2de812b1a4e21fc070409181221dba13ec38500aa129c051827d1126297c53182b08123024425340e19d4e172452b80e0856719b4330876684b304dc5af817112aa2d2c4088375176a2d54169846f068620fa097cde919f63a7c7538ebb1b3204ba112c04516b206747b6813703323c9c67d85a516be05c46c1827f016e0614709818912aa06047c3874d1f622d1c5a88451096a2bb44258b3f1052279c4f481e91692344442d80b50b42255c372822507620eb45aa42259e062d2c408837516ae3bbc2e384c70de2175c43f82011e1a3c7c1ca839b0e3a253c7ae808916a907a641981cf0ecd06665af8ac50e9a2c4c05c8aad0d4e27a44a14137826e09645a5881116b20114112891912361c544808b57168e24740f4819916be01641f9826500aa0eb45aa413796ba09645a5881116b20114112891912361c541ba8b4703d22d7c0cc8137123a254c5aa4137969230bc0fd8b09161e2d545f98b5d13be2d6448c891b0e2a20444808b57123a1d3411883ad0c32015439382650cca04da12ccb55139d08960f4804516b206745ae822504b22d242b88b5516961b1c4088b5f033a2d7424b8ac50e9a259c1698a990c9a09cc3b1821d036d09665af805913ed08960228b5916be06745ae84970c822d520cec9df1481066e55884fb085506665af8ac50e9a0164589891303de242c5588aad0d4e066c5ae80a313d20dc41bf8497128617941128b5f0e9a016423f821b0ae612bc2958a8b033a06641a2422596961de4299421b9692041c137811284033a7c114419b958a1d3427e41438336050a0f4c20116962d440f48833008a2b143a68b470ae215cc5f98b5905662bb42ef87b9037e09443e0888507e21c2c20b891d153a14b410d8225114e245a100cb5103d220cc562874d0ae215cc5f9820116b20acc57685df0f72094444283f1082e2a74212821b044a1afc27881350d21091638c8abc840307a42b98b51008a06fc5ac41e9968e2d245a88045158a2d7c5ac884f03d2109c5aa41e996ba277c370891d12a62d520dfc74d0be60e0209acb5f092e11e2037caeb03f50116022806f026a15c40df8b5516be07a40f383cb16ba2a9c1368b4b044d034674f8ef11ba203420dfc06f0ae2011409a81e703d22eec5af81e5168e053424b820112aa))) (q (ReplayFast.packedGroup 6 0x5bc0e2885d059e107455089dc808b01145aa82d3154d01165aa82d300de01145ac814716ba125c3a68b4b0d8e204456b843f177202544428092812b01143a6806f16aa2d640a38b5d092e0aec0568eef16960b4c5dc843f10221b1c3dd8e1304da15d405a807f0a7a3c0c27b8f271eda3e1c4808fb11d3e00147598ad702a63d746c188c71696171c0b785770f261d2443f8cfb1d9213cc0d9409382a605bc2c7825080970254025820a80ff2d64480874d15ae066458984fc808b2d5405882d3073a01bc5a580050d8e204456b80b516b201fc022889101260cec19c82f907a22bf4390825d01ba1d2c4d2838711be1f64400811481bb2d640378b4b000a224419d82d306722bf402280b5073a03e41c388e105f21c84363881115ae1f64326880101b9024e3a68b5505a601fc0378b4b000a254c1368b590fb21ca4448804510222b5c094807f00de2b5c5a58b5505a600144a987d90d8e09b42418b590e520e741c48891008a20440c581530126278c4a180b9133e1e4c473412991860374159411594de048c45a40f980de2d2c002833b05a60ce457e82f916b22244022881115ae1ca415987d90c9a03765a5824105e101fe5aa82d316ba128c0138b5d092e0fb44498b4b16aa0b4c5dc877310221b1c31a8153007a02c41ce806f000a2b5c5ac874d0712254c13a8707054e15dc134835f068601fc3b7899f0f620b943c988e680df2d543a6806f16ba2d6406e8b5716b201bc5ae88eb05fd03760ce81ef123a254a037c06f16aa0b4c567406f80de2d5c0568b55015f125c15d40ad831206041d8809712a62d5204bcb5912260662037c06f04ea2d52037cb4b0d8e2d5c3a68811004e0cbc562858b0d86180427a80af029a125c037839904d602d40c581810ede0b9c144818710b2075431a81db007e18f458280f101f2081a037cb5716aa2d640378aed109e02d416980b112a6004c16683330ede259c414406f96aa2d641cc8115065e0e2439f802705a623ac562806f05a6009c56288eb0e7e0c845a588110d8e162c3c1824480df2d7413d8af511c60a345a588110d8e1d542c583450f061e2c38384d6804f2d645a88129004e143c5e9851700de06fc2f98b5d01ba025c013850f02522d645a88aed11ba03cc0378b5d1de206fc7b6884f1e4e145c2f98fb117a6216c7818b5501ba3e1c7098b510e7e172c5ac80850b762d2c6c188110d8e00cc490847d0df2231c688811b19f6180c00f80fd0b4222e431a88a9106a02dc39e82dd12ae08ec53389f91eba170c7bd813a812f2d240198b4b0b762d52013c097004e2d540028b4b04e1009e5ac8b510252025c07980ad061e2d645a88129012e03cc5ae802706422d52013cb5916a204a404b80f3015a2d2401382050c3e18645aa839d05a6128c1c240f395da28da056c0ad16aa0b4c55340ad815a2d445a587550d8e20440228b5911222bd409480970e7e2d5416980f316aa0b4c5a586c710222b5c39f89df092e1dcc5dc82b081e7056c19488fd042a1ca450c89bd0f16154c38a80b904e61d22056cb5d015a0c845aa40ad96961b1c4088b5d092e02d404b8ad716a22d645aa839d05a61dcc5dc815301e602b45a888110d8e157443640ad92a60e1c276890505f205244b482511056070204bc12916a22d645ab809705be04545a48833015a2d445ac8b57012e04545a481f907aa140a056cb5d04f601bc05682a0822b0b7c1cc8115080a213a04bcb57073204a45a88b59062e01bc022832f07120a745ac8b57073204a45a8831700de0cbc1c48045012e0a345aa429d867a268c30c82d516a90a360b8889105a6120414e88df1289025e5aa831716a22d2c3aa86c7102202d45ac8b57073204a4037832f071201144488af50e7e0b4c0588953068a1e2c1ba87ef133a250c1f480010f12025c123828d0ca213940f6858b17621dfc35b437596a21cfc09480b905a60c5c037804516b22d5c1978399071222443c584d6868b26641a28a86862f04a45a88b59062e2d241ba831716ba2d5c013832116a90dd60df85730c36268a013cb4916a2125c0948b4b004e0b4c5aa402790221cfc5d880270dfe284a18bcb57073204a45a88b59016a0c5c1ba82d316a90dd65718a110666212a18bcb5516ba2d445ac81290e7e0c5c313862506e90c5e1698b5102521cfc05c84fe848b204439f870709fd04a65a88129048a0c5c5ac8b51025209145a485df1626146444889c907b60e0c5ac8b51048a2d242ef8129112227241ed873f10662c4c28c8497142e1f5c30c8850870709ec4d18619075a2d5218bcb57061f1bf45a442a187320cbc508838d0c320a82122cb5916a204a458985190e7e0914423830f05be1f3c19d8339140d0c3e28c812916a20914589830f16aa056e5ac88910e7e211c02280b515ea0e741698953070e241419d833905f22bf45b088df11c21b3c4a687dd103e056c0aa8b4b0d8e0faa187cb59162604a41228b510e7e211c5aa8519062e254a122cb5902522c4c28c824516262d5c4758b54848b067448e895316a907e641982df092e1cfc5ac824510661cfc0fc8494848b2bb4122876709ad091630c86170c3623541c1412996ba2c4c28c8b51025209140948b5d061e2d52122cb57040a2d541ce82d316b22d2438d8ad70a32186430d8385048a0b4c251420596ae2b5c5a4883316b2) (q (ReplayFast.packedGroup 6 0xdb45d0405f8662020202ecd111b0603f45a58cfb069e0a1202dcb5716b60a64512877d00d20fd202cc16b0e19015624b809880a7214c0c087c8808f05141118250807f2d24088804d099d00d60268ba10a95008e0118b5e804f05f459d4025890a045a011c023004a18ec5aa4025804a2d64287874d0a322b1419b89df004e008c5ae849713ce27a428b8b4b006a073c01989dd0ef2246c46b8ab10622129a01ac023000a2d5c0128b590a1e1d3428c8ac5066e277c5ae8505004e2d2402380b50766015c439821b097a028a011c02516b2143c3a68519158a0cdc4ef8b5d13ce145c5e98023006a1c6c0198b4b0b762d5201acb59004a143c3a68519158a0cdc4ef8b5d17a600d42dd8b54806b009c5a4826b16b20094287874d0a322b1419b89df004628dc27d80a316ba053424b8901033603cc5a588110d8e014c0ec80250a2e384c68884c116b2143c28c802301e6360c07e8845167e3acc74f8a730fca188c5aa839d158a1d34013833713be2d740a684971202066c51b84fb16961b1c5a4826b1022014c17680a30a0a14247818113016a171c4f389e91f0e3ec45e9818b0302025c1018f27069e04ac75389490de200d40588b4b04d61f042e288f701e2093401f80750d3603fc1f240359dde0804786812f0199008e5ab8399004e00945ac850f0e9a1464562833713be2d740a6849713ce27a428b8bd30a0a2d542dd8b4b0f8201bc01981cf13921ff44ee891b0942176c05c877911ae2ac40cd8225041201640e1802309f601542fa80a300fa09340938065006a0de405f835500b6031c02e84e8806b03bc01a8083049e016c02f825280df2d64012850f0e9a14645628337169201545008f5d004a2f4c5ac850f0e9a1464562833713be2d745aa85bb1696011c7938d83118e344407e80b7169202c4013885b16ae1b1c40880851d3e0e6477884971eda279c4f48f870a2e384c7d88483041227e447781811ef6180c10183b119f60d3c2d085b7167e188c263881116aa2d5c3a681bb0f0608f202ac02704d600942878bd316b21d3428c8ac5066e277c5ae8b550b762d2c3638811029a125c4f3851700aa0604037891b0be62ac40cd84fb0146014c0ec405596b2009c0128b5717a6143c3a68519158a0cdc4ef8b5d16aa16ec02a80b104d602d45a587c10d8e20441cc814d092e279c28285090762091c15188bd051e0d64065803d0bca11cc4648077123617cc55884fb0146014c0ec407796961fcc4d7840a80df2d2c3a687f30816046c490403d96aa062c22b803d05e901565a5850f0e9a1464562833713ce27a428b82570fe6102c2f5861d1241011e0138b4904d602d45ab80250a1e1f041cc8b590e9a1464562833713be2d740a6849706f60dcc04b890b05462e840ec80a2808b202c22340378e2e148a012cb55139e2d640228b4916aa011c03b89c91d660b4c74f8d0f09822d2c6c1809501fa01bc7d8814700fe24047c3857516ba3db479384970f762ec415d8189030200941d88eef006e19bc2af8826806f07545a588110d8e054c7ae8ad710fe03ac781874d1022272c5848b0f1c262d6448085c713ce27a454981cf03d21e9c39380370e5606e40e982b70f2100965ac806f16aa011c0a38b5d092e0aec0c0804516922d2c1698bb10e9a20443dd89cb1c2601fc7938f6d0aea3e1c4808fb11a1e360c07e80950d8e272438d85c715ae02141ce84c1070a27ec02a8001051620cc6cc8845167e024c01280ac81272d2c40886c702a62b5c43f80eb1e0607545a588110d8e054c7ae874d1b062b5c6878b4913d22a4c10887a719f603ec3968a15035e1a3438689411dde04ea037c74d16b201140238b4916aa01bc169809512c62d2c36388110e362b5c40088610e2a21bc04940ad969216f42ea877b02e60a42037c74d008e2b5c5a586c716aa0b4c04a802716ba125c28a839d10221dcc01e80ad00de024a056cb5508ee0fec17a406f90de29842ff404796aa273c5ab8b5505a601145a48b5916962044363809500de1d345628575008e06740f789df1236246448e83370c86087438a83ad0b562c3c5848a4b149a262402a84f70d1217540128290808f2d5403785751eba3e1c5ab8b4b0e9a3ec41698095008a343c6c180fd0d8e204477880851d3e13045a48b5d1eda125c3dd8bb10576384c1ab81530312060479383bd076227ec02a82c710663acc6cc884516fa2cfc31184c70d8e1fc443f80d0804b0094023406f96aa01145a4806f008e09ec07a86050e9a0baa037cb5516961b1c56280ad05a60254408839d00de218414d80d7087600f41798b57065e2d54071830506121c941c740d796aa2b141698b4b012a01bc36380ad10c2204406e81f101ae1d2c08a40d7958a2d541698b4b012a01bc36380ad10c203740f88b59008a2d244e488911022162c300816f04da03e424c88e104321e4c43a81330e2a21f40ae815f0ad60edc12881b501ae0c1a07cc2d3158a09b45a586c7102205bc300858b16b201145a489c9112202544308bb102a618d40ea87930606048c0dc88e113c628c4128816103f903765ac8045169227244488b5505a62d2c04a86c710221e2c5d8815304da089a056cb57065e0e743a686c303890256241826c80df009c5ab8ac5065e2d2c363881116aa0b4c1ce804516922d7424b874d0ee614545dc86c302a6) (ReplayFast.packedGroup 6 0x26401c809716a900fe38480fa807300e40118b5b16ae2d7c2b48b4a8073008c5ad8b5716be15a45ab8399015a1d340038b4904d602d40088b5f00462d6c5aa847700720ccc071808d17420ab201ccb5516be2d5c0118b5b015a0e64468803916920a6423b80990986088474f8d110982360c07e80b710223c0c7788b5900222ba43a6889110b602d40038f871e4e3d7c5c8838b0712217c224803f1c26374448d89190a26155c38a8b3f0cfe19cc02989ef07be0cfc0b284c70222049467d88e711be01d447d8a8311e228cc121844d042e19246cc8f6b04023a9c2ca816701ad04466888d9916f9042e10986a0807f008c5ad8b5f1692038c27b80ad16b20044574874d1122001c13580b5007e0f145ad8b57053211dc5c884490e6e24ac25480790d15038e1b68574815b2d7c1698b548133008c5ad896316a9001e0088b5f00462d6c5ac8b510132145c224850f01e62d5c00380ad0ad22d2a003cb5f0132143c5a88b59089203cc0118b571692001c4398331065a1dbc5ad887716a902b63fe89dd024e185c4f680ac800f2d7c04c850f16a22d6422480f316ae008c5ad80e3000e2d52071c5691695001e5af80990a2e11245a882c11b3220440088b591122143c0798b5716923c0c68884c110b60e647788e1317a6172c39f8de71f0e3c9c0118f5f16b611dc14c80e316be2d24058802316b602642878b5116b211240798b57053211dc28b82c11b32344426080b51de2384c5e9873f00223e1c7af84f7138e26e42e2834703022e9439b8085027a2b0455d8f6b1b0614dc00380fd16fa2ccc6e880b70b6e0b7408d40e381c61be4490847d1d3e1e1411089d10c06007c092813119f6360c41a823311ce237c03780fd11f62a0c47a88f11be2255c05b844d0c920ed43998b9d05723a9c10085c9066e131c1808a331dee3dac06b40e3833e038a003cb591372271c5a88011000e20b41df40e38326177424740c58ffe045a04cc02316b615d45aa408d96aa0222003cb5913722d4439f801115ea1ee452a84d1077e06c4397810b000d0176065834c80b73d84071401180462d6c5ae801100b611240468b5480b7008c5ad857516a900b60c28283139500465af802316b62d7409a801116ae2d642e38eef1b06231c2458f6d1f0e3c9c7af8b491a22216c07e802d1e06016c28b84490a1e384c07987e5120237a442289cd167e014c26386f1073e1c0c0668341019613147bf8a89072a1ffc5aa820100ba02145ab8b5912021d345a580b90c5e151c0fa89eb067d016e0118b5b0aea2d52029ce9f0c4500b60088b5716be2d645a8802d00462d6c2ba8b54805b112428780f28023008c5ad8b5d005a014c1498011089202345aa401196be0b7c1718011140d014e5af802316b62d740168293169221cc198876f10ee2d52016cb5d00462d6c02d802d011a2d52016c02316b62d74029805b16b22d7c04c80c50a1e03cc48085b309f61d345638497029a02fc5e9850516aa2d7c5ae8b4904de02d40428477053202c40c085c5075e00b41358b5d029a125c19286ca818b008c5ad857516a90266029805b00462d6c5ac8b5101e6258c5aa405380b6008c5ad8b5d00a62d54046c13516962d7c24b808501320a0c4ee405396aa2d7c09485171c26008c5ad8b5d026a360c68880fd118e02344228b3f0fca048c5a4826b029a3bc43a683991696204424b808508ee0a64058818107623a7c4e886231182131c02982a3091a13ec03286ca80a702346f4802316b62d7409a8d831a2203f45a48dd11bb637c45af80b1010a06041d8805b0e9a02e414c84770252145c70988c7108a2cfc091850f029a3bc475983991696204424584971eda3e1c7af8b5900a6230415183e316822ac452c891b040204441a7847d0c5a0312016cb4902f6013401686d6818b0644300408d96be04a428b81230a1e14145a4805b16aa2d7c5ae802316b604d45a5874d00a22d64576826f016a0e64408808508ee060414180b90762180c3c180c5027e1aec18d82b501922acc3518113123624641fe862d13e623dc4fa854b0912098c046412980462d6c2ba8b548247016c5af8b5d00462d6c09a8b4b16b22d4409181290a2e143c4ee81271156065c5aa412980462d6c2ba8b54824f204429886170065048e778805b16be2d740118b5b026a360c463848b1eda3e1c7af8d1101fa02dc25a81230a2e143c7098451167e36645be8dd10235048e0118b5b0aea2d5208dcb510b96379c7598ddb12ae080437284c70221035e06e8f09073e035c08bc703072a04560668a8901f30d047bf80f882233c9c78180dd073e1c0c0668341019613147bf8a89072a1ffc06b8f151e2e261c78483631dee0bb409b40ff873e0e543818a8901f703347bf834d01f3131406540f186fa1c12077c37d1ee503ae4a7870481c7253c7b940df9e1e3c8206ecf0d0de9035e7868f2081a3169c36d400b80161b6a066cfb10e01032e7d886bc818f0c0c5a740c58e9a06ea05fcba5033502b63f4814e812f051c5ac4011802224fa04ac6ab16bd024e23b86928097012c5a84045808a2d4a00fc73f003d02161128b5e810703f4107408188722d4a03fc0df16a501f6307827c80ef05fc5a34075818a01be13f85a080b711240118b5b0aea2d52029cb5716b628941cc8b4904d602d414c80b108ee0b4c02d83f500a6)))) (q (q (ReplayFast.packedGroup 6 0x48e5af82d316a6145c3dd41219226228208fc5590f3900460088b4c805b3acc016411b96be125c0c282ba81b32d1c43383a90b0a2c3204ac5b901b100ee1ca839b012a022c01d411796ba3db4245808c822b277c4dd403396a6181401940fd99f22d1c5a48d0f114a170204ecd99169a2d1c5a488a501f9019e4898aed0892198c0334033894217c4019892113da227a02bcf0300ae2d6201fcae913be2b0c48084c880770e541cd8aff007e112401d40199a222d2400c809c8227181c424840281df03bc5a4403d83a22d2a00bc4f504d6053424b820d031e10ac00b803c81772d744ef8ac50e8a2bac05d41118a7e2d6a086c6090c0a1faa045c08b1eb9041e36a89ac81bf222406f40ff9e06037207eccf91a1e01d444740fb968e181440c8b0c802f005c0e340f985022d7a079c76112362aaa077c681119503ae28787d881432d5c0508b5a81c70ecc16440a181420a5c1ad40d788922c4c1d981ac818b2d7c16587d8817f2b6c5aa40af99f22d1c5a48d0f015d01d667c8903168d00e601c844900e902d60708ef6812b3d840778095019a0d3444b80ca813b1f4c0ba40579a4e349404e811f02421ffc1ca8056815f229418c409d8fa606f404e40ad82b20f3201dc0f10075026674f8318812b03ac384853f1ed9022e2458978810f0b4c18f40799e06037478480df01fd019e4898aed13ad0136576804c80cb2bb4376405796ba3db421e8056809b2404558402d971200da00dcf0316b2006c39683270da600b2018cb5303be294a016cb7b0de200b2013c02704fd008e0038b5f00ca2d44026802316b200c4489800716be01945a88023009a2d6437e8b5700620ccc5a9851104622d52032cb5303c6291a026c00716a62d7c288818516ba09d45aa40238046001c5a48b5304ce02cc5af83dd030a14443f6849f03da22ba025c18504e9008e0038b53004614445af403d96ba053427a851508562b2a011c03d000e2d4c5a480b304ce008c29d8b4b16be0f740c287ed046e11640f281ed04962d440258b5516b22bd444884ed079623f419588c303fe2a1c36486d1015e2e52025c7ad164100f60038b4916a602cc1338b5f0fda06140f683dd012a2d7201bc9a11291008e5af800716a614440118b4901661fb40f6826707ba17bc3cc4023800e2d4c5af8b49016614443f681ed04ce0f740118b5b16ae137c5aa80b1074e0f2c334833503d500a60aa83228047008c5af800716a62d240598b5704ce0f7428887ed03da24ec0c2845916a208dc5ac832b15ea26f44488b5501620f2c05782a50e420004461868f0da22a1c124802911be019c3474029950208fa011c00716922d4c5af81850a2202cc3f681ed04ce0f7404a8b5c803f0b141ae836116d5001e00f8b590052001c30f8b5f11fa008c5ad803716aa008c4b18b5a806f2c4c3a6831501722d545ae847705a6125c2354029800e2d6400f88fd005200dc5898314806f2d54011896316b500d60f9802d873e0312014cb5f00462d6c5ae84971692001c5ac801f11fa02d43a6802904d60534016802316b6258c5aa402d95922c4c56384fb017e028c21a83c716aa15d41b980348053007c003802316b62d645a8802912c62d52014cb1301e5007e5af801f16962d5c011856916b5007e5ac8023000e00a400f8b5f005a008c5ad847716a900b65ae849710221d340038b13005a179200fc00716b2008c00f802992262d5c5898b5b0e9a1cdc5aa8299074e26f45af8477095201e4169802911fe022c1a8868b0781007e0118b5b16ba2d545af8477003e061424b85e4803f2d745af849700462d6c5aa84770bca2d7406b814d0e9a001c58988110e762d7c24b8b55169202c40118b5b08ee2d645ab8299074e244c0c0895501320af400f84e506961d1c05f80a3086a0f1c056804d0a9623045d0806506de123200fc00716261d344088b5916be255415e80b90302035c39d8b5d00462d6c5aa847716ae0a641d38b490952012c0118b5b16ae2d5414c800716b21d345af8477080e04fc5a48b1310222554058818101321c1c06b8b5d074e244c5768797003e20d40648ac1010e118c01e81950052069c460823b006e0d42043c02316b615d2025c04b079623fc2ab836f174100d601a810680972d5c1d3808712be18a41a9874f0095035e5ae8b5f00462d6c5aa80070e9a204406b82650e0e021206bc02316b62d745aa8b5f08ee125c2f28b5d16be2d445a4802316b62d5c5aa8299000e2d643a6847712262c4c1a584a9086601e41e38aed016220440c08955057a026455880ad009a23042aa40ad85860dcc2ba409996ae143c19a8182812f11dc206408d9e06035a03ac6f3167a0d9408b40578e06045201dc0cd01f100e63798b3d01fd00c64488030804f16a4502401181fa16a4013400780462d6c5ac8b5f0022001c48088170aea2d52003cb5f00462d6c5ab80070ad22d2a003cb59000e00440118b5b0e9a204401d89ed13de01d401c403b96b200440118b5b16ae2ba43a6803b011a043201dc05716b2001c5af802316b62d5c42f803b12362464019808c80772d640118b5f002200ec5ad89d5011901d65af86f916aa15d404485171395015e5af82d316a900e64e48831091d001e5af802316b600e416f83d700722d7c0038b490766015c1358b5710e60cb45b8802316b621dc5aa40398022) (q (ReplayFast.packedGroup 6 0x169400880b700ae16a4037406396b61b1c5a388230026190c3c387570ab6153a015c09908a600aa014c7f1036e00a42c6401b813e058a00bceb30169004e00d8b5f0a1e004c5ae801b16be028c00b8b4916aa2d1c5a68063092e09d45a9895502e22d2c40c8b4f0e9a05444e58b4f01120b4c5478aa102de01ee5a58b5b08de10fc5dc82be80070074048800280272d3c0578b4b168e208c5ab8ac700360d9c5af850f16ba028c5a884f5002e2d245aa82d30026006c5af80a300c5004e5a9807b0c0a1d343b980fb169a03d44e580e9092e004c4a38b590a2a09b44e48aa116b6224c3b1817710b902be00d8b5f16ba2d541908b4c81572d1c4118b0c80ab3a7c02a407f9e0601fa02cc5a5002202dc068806f0dc62cfc311831d00e63c5478b8987045225fc02c40a380362d7c2878b5505a62d745a3801716922d341908b4b0f762d4c419860510321dcc06a8526804f16940138b4c813b3e045e040959efe2f02046cf870199020e7c3859880ff1bbc06e4073898e0372037c06f0b6d015e59985b680ab1ac43d4405388921814132821e807702545a7401381d62d7a007c00f002500e622480c2806f0ddc02940178036005c5aa8b5f11d62d7401c8037168e2d34031827516a624340394039969a006c00b8b5516be23ac01b8b5d168e09d40b88955030a2d2c5a98b130cf100de00d850f16bd00d608f8b46802f2d3401a8b5d16be005c5ab8b55168e09d40b88b4b0a0e15d45ad403596be143c00d402d81ea2d3200bc01716a62d7c00d8062802f2d3c5ae801b169a09a45a88b5716aa2d1c40985bf002e079c5af850f02060f2c3ec8b4b005a2d6a00bcb4716ae16fc4098b51169a2d7400d826916aa2d7c2878017158e22045a586f716b61b1c3a68770805b07942cd401b80362d3a015ceb3024d006e01d8449168e048c3a68b591eda2d745aa8cf90b4a2d346cc8027016e034404e8b5b1ebe122c0558b4b1b060e4c5af8f87092e11dc08d8f270056015428485050e82384c5a48d11010616dc59f8377007233e42d28b4d1b32009c05b80ab1b060e4c5a58b4716be00ec22481230e9a2d5404e8b5b08ee2d745ac8497023600ac3a08d11010616dc06880551c262cfc1bb82d311de2d2440984f90312060428285091e4e3e1c2458f5f1eda0ec40718f0300a6006c0168b55169a02745ad812316be11dc5ae80ab1696125c5ac874d0076112416988ef168e015403f896108fa204c01b80350f06015c09f808d027e0fe4057408d812e1b3202bc31b01920644366403596aa048c3a6803b08922d345ae8b5f092e02745ad847702362d1c0158741169206040c483b1102602ac5a582d311de13e40718cf90b4a366401380b71b060e4c68880830b6e034402a8e13167e0ddc0298ef1098e14142848f271f0e122c7af8957011900b65ac81230e9a00ec2248b4d16ba2d7c04e8b5b16aa11dc0558b4710260cdc512802d16aa2d3404e8b5b16be11dc091874d007611245ac8337158e289414c8aed0d2e0b4c1cb8556805b2b1c04b831b16a204fc057401b96a237a46f88243005a006c77885c71d3e00d200dceb317122d742458f6d16aa33e45a38201003603fc08b839f1dee015c12c403996ae3bbc2e38037146e21c45a88de909f63acc029814d1be2124405184c7048604745c4820100723bdc070801b0b3d046e5af8b55168e01cc169846a815f2d340a68b5505322d7c23b849716962d1c169802b072e23bc4d487410302062434d8b490762076c1bf40ab969a02745ad813516b9027601d8449168e048c409874d16b22d745aa8ac516be0cdc4f389e9067e0b4c2dd8b4b013a1d3437c8124813b145c339403b96aa2d342ba8b5b02461d345a3803b16ae2d745aa8b5f05a62d3456789c3169500ee5aa809d00762d745af82d3072e2b8c198832d169a125c3b784d6813b2d7c5a381230e9a2d745aa8b1305a602743dd8b4c813b2d7c3738b4d092e10fa03ccb5503ae2d1a01dcb4d16aa15d45aa8b49169a04c47938cf9168e229468780110b4a02ac4228de91ba2376c6f8809d069200ec5a68b5d16aa046a01dce130ebe2d7409181371b0636645a88b4b00423aa43b280b701a20ddc37289491f0e204c3a68f6d16b63d743e585771de20b6c07f8e9f03ba3bdc06f8079007611144318107163202ba098cb5f168e048c3a68b55026204ee03982d308822d6a09bcb5f092e1902098cb5902462d7c3a68b55168e244c5898ad10e82259c5a640ab968e048c5a486050e9a2d745aa883316be02ac5a38b591692048c5af883315da128430288130e9a2d745aa8ac5025e04dc5ac8123158a2d245768b4710262d543f1813116be0b4c0968121099210745a6413196962d5c36389010b7e03ec09841379362149c38a8b4d1696125c09c40ab96b611dc0558b4c826327645c0412f9232279c2644129953e1d4c3a88a1b10d61b7204cceb30b3e05b404c4127834a026200fc295003d034e06982cc809b1d144074037958e1d1402640359d662d5467c8b470726020c6f88243005a2e243788ea71d760e7c01a8703019a0d0406584c51efe2a241ca87ff03e609e459c403594e600dc75386f114ae00d2046cde716a23bc47b68b5519f22d1c7598201171203fc046801b073e3bdc02b8370824b208c1c085b10b39048e5ae8b5502462d32090c91d0241) (ReplayFast.packedGroup 6 0x22444e483db075a2d5201ac00f16922d645a885df12262bac498400f96be00d428b80070166003c116805f05ce1f240588b54801f00d45a8800f16a900d65ac8b5f006a00ec5ad806316ba061402889130166019c28b8b5d029a2d7c24b8023158a001c0e6881d09fa242c047406780762d6c5af803516b2018c5ae8185000e02cc133851b0f5e00c40f082e70f75018e0118ac512262d7c0238a7d132500ee5af8007006a2d5428b8b5f0166099c0c287af03c200ea01ac02316a22d645af8185006a2d5407c403596b600d45aa404d92120bda007cb5f0a2e2d640118aed0166003c09082d3059a266c20e804d16b5011e5628114807700c44db40358e8a2bb4489806712ce0132014c753136900265af851716be2d540048b4d030a10ba004c009169a2d5407c400980262d640048ae9013e2d3c5af8b55168e2d6c4ef8029009a2474090860905a6033c5a687b3030a03bc01d8b4b100900a65a88b59169e00240098ae916b62b144ef889116be2d545a380990052244c4de811505fe1c3c3a88b4d030a044c44d82bb0496126403180bc80530264009800916b6277c5a78ac516b22ba401a809f16be2d54169836b16961b1c5a6818504da230c390876301262c04045801316b22ba456989df112219ec5a78b4b0d8e2d1c4118ac5139200a45a78b4b0d8e2b140f8887510f2148428f88b301561972014c04700522bc42dc85d50ea2109422a857e81172d240678261011502665af8b55169a06141f7408b82422aba004c009169a2d542ba405d96b22d1c017829e80132d545af800905961e645a6404b96b22d1c01789a2801302645aa82bb169e2d1c045882300122d6402e8b5112ba26f4009889116b612640538b5f16aa012c5a640a796c21b445438145017502665af81851699022e5af8b4b16aa0b4c2bd8b5480c72d644de801311222d1c0a280990b622a1a02ecb5f16aa0b4c02e8b4d168e078c0048b5f030a044c04f8b4f16aa022c0a880130e42230c1368b4f168e208c5ac89bd002622445ad8b5f158a277c02080a7018e17343f881451316018a02ec08b03c6004c5ac8ae9001226f44488b5b169e2d7c5aa8b47090205e402e8ab505ae2d3446f846d04be125c017868f028608d2045cb5f16aa2d2c169805d8af62d52004cb5f16aa0b4c004879916990026045809f16aa2d7c043801316b22ba45ad8b4f065e2b14448805d02a22d1c411839705a6297427b860911d62d2401a89df00122d340c287bb04da1c844618ad30cf61a140498b0110ea21e4290851f116602ac32e80ef007502ae5a780db0ea222c4014408b96aa2d7c169857a80bb2d7c5aa8b4b05a615ea01ac0c316be2d5416980ab16b223f40098b5f169e01744de8b47015a2d2c4f58035013e2d5414c8477011618340e489330781022e5a38b4f104626ac2df8b550c8a0e5c4d4405d96b62d3c02e80b5015501765af805d030a2d3202ecb5f00ba2d5416980cc80bb2d7c02e8185169901765a780ab16b6036406a8035168e16fc4d5808b0a0e2d44069882315ae027c5aa8b5f02a215fc56683d902e6017206ccb5f05a62d5206acb5f16aa2d2c240864c81a72d1c0f18acd0296092c409822e811702ac5a389ab169e027c5af8b490c0e034c5a5879d0116287451640d396aa2d7c1698a3c819b11045aa40ab813e2d3c5af8b5505a6034c05588eb001e033c0c680c881572d644808b4f168e02ac4118b49013e2d545af82d3072e16fc00988911392033423b82991352107c49783c4819b004c5ac8ae912022d2444883a501562d1c4f58b4f158e208c5af85bf16b61b1c4ef857f01b203340c28b4c819b2d545af82d30e4102ae5a58b5f02f22d5424082d30c99027e5a7809f01562d5c0618b5f16aa0b4c06780c9030a2d32064cb5916be004c5aa871f04c208e2061c51716bd02d65ac801300822404563899302520452055cb4d16aa2d5c0558b51168e02d4283896316b502d65af8b55169614441b540ab969e2d1c5b28b5f169a0614288809f16ae16fc5aa843712c62d6c2f5409f969e2d245a680ab16b22d5c480801315d22d7c0c28b470b7e2d5444883a505a6145c04f8b550fc5027e38f8b4b047218ac41181e516a2043404f80af112a1c82057c57516a902ae5ac8b571202004c5ac889116922d5c0578b4716b22d5c5a78b4d16aa258c5ad8ad713b2004c5af8511030a0b4c27f8891169216fc0f1810d01562d2c411809f0d8e15fc05a80ed03562ba445140b593922d5c3378250815f2d4457a883881572d7c2888b4d16aa2a9a04ec6c715ae2d7c0098b5510de024c136408b968e181c5a789ab006a02ac186805d968e2d3c2df801316b6277c3ab830b12e9008667c8d0f01fa008202dc05b00b900ee5af801316aa1c7c5a78745168e208c562803b0eae1d8c1364035968e26ac01a405d813a01747b5848b022100ae74f802a80330e54544808b0e12124c0468f090682005c065801902ea159404a408b95fe1c24046808b06810176078805c815b2d545af82d3090205e4326409d95fe1c24046834d0117032c04a809d0116208202ec08d012a017204fcb470ab6027a053cb5f0026002450d408b81163d7a005c00b0147009c189409f8d020f32035c0e500d500f60088de916a2029401e812a8133029c4708155015900d6308803480ab3acc598805480df))) (q (q (ReplayFast.packedGroup 6 0x3c0c78b80730ffe0e7c00c401d96be004c5ad8b5516ae1d3416987370455005e5ab8b5516be00140098b5915d20bbc5ad829908ee1d342248b471026145c339807104ca0e5c16989210a6a00cc44f81a307be16c428080bf0aae04641bc836d021100465aa8b5f09020b4c5a6826c8007343c67c8b47169222940088b59000a12840008f6b1de22d5c009881316be2d5400782d31e4e3acc2d28b5b1eba14fc0ce891d12320eb438a812d1c262eac5a68d991bd221143f280a5167e1b941008b891d3e20f403f839f0e06023401a80cb012a2a241ca80df000612041364005969a2d7c2878b5505a6005c1908b4b0ee600145ab8b4710262d64009896304da2d6c2418ad713be1b1c17488830c86126c5228a2f14de139c2328248802f2d7c2878b5505a6005c3ec8b5a802f2d544c18b47000a2d5c5a586c716b2004c00b896d15d21d344c7883b02d2148a00bcb47000a2d2c5ab8b5f0a1e2d541698813002e156c3238157004609b200dcb5916922724028401796be143c5aa82d3013a09443638b5900262d1c574874d114606ac41d4005969a00145af8b5505a6143c3ec400596b62d645af8b55001e0b4c197850f072e27f4043812d11d62d1c4098013002e125c4ef874d064200145a5805102a21dcc5dc81530c6a2b143ab8a1d11a2190a00bcb5f16aa143c6cc82d3154e2d545af8cf9001e23ac03a8b47169222946878b590a1e021c0968e1305a60cbc1cb89fd00ba00f46f48b511ed62d645af8b55001e143c043812d1c2633e45a388eb16922294687807500de2cfc0008eb31712360c5a58dd1004201542d28011016e034401b8b3100fe0544009853f10263c9c4b18f5d073e1c0c00b8ef10091005e7ae8d831696003c793800119f2005c06f83951512025401d8f7d104200ac0834005800a2d4a007c00916b22d7c009800f0892006c28780288037003c5a98b5900262d7c5aa82d306d20dec018400f969a2d4c5ac8b5f00262d545a382ff0e9a04ea002cb5f16aa2d1c07a82ab005d000e0008eb3107a360c5a58b2f00060074048864916490006000800916a500065a68b5f001e00042878b55168e010c5ab80f711d62d8c27b8005004a0182002cb5f001e2d342878b55093e19045a3804316ae03dc016400180022d1c00285b904c62d545af82cb16b22d5c4b689ab11fa0b4432d86710a922874272829b16b61ae2000c00f16be143c5aa80010c762d32000c00916962d345ac8b470c26001400d801f16aa2d7c16582a9000203d401787730101006e48a8100800300145a38613003e003c5aa801b130a2634028807d0001006e5a380050b72184c409801f001e2d543c780771692000649e8001003500160028b550c762d32002c00f16be143c5a58b5f00822d5c0028b4c805b003c5a58b5516be05440164041801e2d2c5aa8b5f02a22d1c3098b4d005b2d7c5aa843b16962d1c409801f001e0b2c00980c5093e09b43ca8b5b17721d2c548888302a61db417d402581ea014200fc01f16aa18ec5a6401f8892007c5ab8b4d16aa010c0048b52803f010400f844916aa003c5b184f7168e2d7c043860911d60094028802d00c100965aa8b5f089210ec2248b55169a2d7c165802504d901065a987fb169900965a38b55001e03140098b4b16be05444118483055d007e0048b531625006e197825a801f003c0048b52801f3c0c0098b5915d22d545af82cb19f22d1c409874d001e006c00f84e31699007e0078b55072e2d1c0208b490c0a0a645af84770e9a204c0098b5915d20b2c5a6849f003e2d345aa8088803f28dc0fd87410a620114019804d16a214242828053169619fc34b804f02820d6c0348353075609340e583fd004a0284054809b04ee14040d0813f003e1a1c085404596be2d5403c80b9085d006e5ad8f5d008e067401f81fb158a0bbc0978f270666246c7788b0f161201e41cb89e5070a2b8c27b812d03522d2468788a5169a366424f813900ea2d2c6c1806f0e2a1b1c74f8b3f008a117402c80f510660e7c6f4803d04520144157877714ca170c3ff839500b6124c784801b0b3e1cd41848a6b05f901465ac8b4701da01aa020c00f16be1d340098b59008204b416c80d713aa01345a64041801e1d345a3801316b22ba45aa8b5f05960e5c1d98b4d093e010402686970a4a03cc45b852f169625ba026cb5f00262d545a389ef13da041443b404196aa0222007c01316b22d545af8b571202205c0218b4c800f003c5a98007169900ee04181f7006b0d34224834080632d5c5aa874d16260bfc4898b5b053211dc39b8556801f003c5a640238ab61f1a001cb2f0006006a007cb5f0a2e00d45a88007030a03040188a7b03c20b9c01181cd001e2d5c01d8b59108e2d743dd403b96be145c5aa8b5b0ae900a6484804d008200a201ac0230e8a003c5ab8b5f030a00d428b8b5512ce01945ac403596be06145ad8b5508ee145c1698466801f2d7c0c28517001e2d7424b8b550575003e0078b4916be06140118007006a014401a803b16b6018c5ac40518a2e030453d8031039a078417387d714161f2419984f716b20954574844f0bb60f7c5578ac516b62d5407c403b96aa00d40078b4916be001c01d851b16b2008c4898ae91122010429c89b480772d7c0c28a3b03be07844db403596b200d40608b5f0a2e2d440078b490bbe) (ReplayFast.packedGroup 4 0x4c5ac8ae9168e204c5af8b550002000c224851705de19cc5ad8b4d12aa0212001c00116ae001400580010022000400a8003169900565a38b59000a2d24250800116ae204c5af8b55001e0b4c0098b5b033a277c3638ac5123a24641d68715025a11745a680f5092e2b3c00d807a80232d2c5aa8b5f05a62b3c5a6400b801e2d541cb874d00262d645748b4710262d7c1698ae3066606745ad84770532193423784110832102404b806d0b621324143889880071d345af8b5505a6022405c8a9880033bc4002801316b22ba45a3881316be33e40018b511bce172c00584490a2e0bbc4bd8e1316b63d7c5a68d99005e009c0008b59168e001422d874d002624840c94001969636140e88393164e29641e98dd100020072005c00316a2002c0078b5516ae0e5c0028b5f05a62d640098ae3066606745ad80af1699002e0258b4c80073bc4002874d00262d645748b4710262d7c67c80030892145c1778e130ce62d6c7af8b4d1b3200bc00b8b4b1b0a07441c983d31ba2039c000801c8007003c5aa8b57072e00145af82d316b2004c0018ae3066606745ad80af1699000e0058b5500062d7c23b82d304da2d32005cb4b002100060008cf90146009c1c98057167e080400580371ed6003c7938b590026224448d80150266043c46f8d1112a2)) (q (ReplayFast.packedGroup 3 0x112428b850f16a62ba451b4001800a000c5ab8b47000218245af8b5505a60034004800a801b03241708ac7001e004c5ac8ae9168e182c307800c801f2d4c0c28b4c801b0f7c264400b802600045a9800c800b2d1c0008b490c0a00245a940038012004c5ac800315d22d1c0008b530c16183c3a683df0472002c22480390d2e2d540028b5b05320e5c5af847705a6155a005c00516b602bc5a64005800a004c5ac800315d22d1c0008609001e2d7c5aa819d05de276a002c00916a5000e5a380010c12003c5af8b550a1e021a000c00100122d4a000cb5f16aa2d640098005000200fc4808b5b102e15d45a640018e9a) (ReplayFast.packedGroup 0 0x2d3c003800100062d5c5ac8b5f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040000009000000040000000000000000004084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040000009000000040000000000000000004084000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040000009000000040000000000000000004084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 98, 174, 204, 207, 234, 243] 0x8040000009000000040000000000000000004084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
