import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x117e2826c)) (leaf 0x1d62b45582b)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x720c414827) (leaf 0x1e234464851)) (.fork (leaf 0x14a23444885) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d2394718a5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13d84a)) (leaf 0x1171b3)) (.fork (leaf 0x1be1842f81f) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a626c4b893) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1528f4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1181ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13a8c4)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1962ac4788b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b8e6)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1c43782f) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a454869)) (.fork (leaf 0x1822844f89d) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1c61ac31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x116a2b)) (.fork (leaf 0x16e25c49817) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2b9)) (leaf 0x1ba3346588d)) (.fork (leaf 0x10117b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 29 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(start h 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x11e635270)) (leaf 0x15a2944682d)) (.fork (leaf 0xf21642b849) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35469895)) (.fork (leaf 0x13222442809) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1488e0)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43584d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744681d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x133e6027c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742c851) (leaf 0x70060))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1568fc)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1f21e43b859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10714b) (leaf 0x1e23a458871)) (.fork (leaf 0x16a2b452825) (leaf 0x108609264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12964b494)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23644c859)) (.fork (leaf 0x10f18d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16bed029c)) (leaf 0x1aa33462885)) (.fork (leaf 0x1e21c436831) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c230450891) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1438d6)) (leaf 0x1f22e45a839)) (.fork (leaf 0xde19c31827) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c234450861)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622a444829) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 34 5 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11b62f26e)) (leaf 0x1622b4558a5)) (.fork (leaf 0xbe15c29847) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1b635469853)) (.fork (leaf 0x12e23c43883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1478de)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3184b) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2844e895) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x130e5a4b2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10aa13) (leaf 0x5a034))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16a25449885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x119802))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x126e4648a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe16c2981b) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13a2344280d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x165ec4298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc34851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e891) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13f6774ec)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea19431845) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746c861)) (.fork (leaf 0x1b22844c897) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 36 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 33 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x139842)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642a819) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15aeae55a)) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x13666527e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13225c49817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x18c711620)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21a42c839) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x12c651278)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1706d95b0)) (leaf 0x1ce32463847)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629c528a3) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x148e8a288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd219c24829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ce39471863)) (.fork (leaf 0x13a26c4581b) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0x1021c430841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c879)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 38 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1378be)) (leaf 0x1762ac4582b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xd20e414825) (leaf 0x10e1d1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x14fe9828c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12fe584ae)) (leaf 0x1ea2d452895)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x4c018))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1538f6)) (leaf 0x1b232462889)) (.fork (leaf 0x10c175) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x104e02262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x125643274)) (leaf 0x1e2304588af)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14c868)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422744c891) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13be704de)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219431825) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1422644b895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x63e)) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1622a4538a5) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 52] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 36 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(finish h)⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x11f637270)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21842c855) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43284d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x134e6227c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c21842c851) (leaf 0x7f07e))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1181dd)) (.fork (leaf 0x1aa2d44a885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xb4561234))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x12a64d498)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23644c859)) (.fork (leaf 0x19e23c4380f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14f8ee)) (leaf 0x19e32463847)) (.fork (leaf 0x1e220438831) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x10e1a1) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x146685286)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21a433849) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400708de1b836050060)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc30841) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(inc h 31 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 34 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1388c0)) (leaf 0x1622b45282d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1121fb))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19226444887) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x153ea053e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13e8cc)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2c851) (leaf 0x43))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2644a815) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1558fa)) (leaf 0x1d232444849)) (.fork (leaf 0x101177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16a2a452825) (leaf 0x106e0640a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x128649490)) (leaf 0x1822c454891)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c236464899)) (.fork (leaf 0x15a2744680d) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x168eca29a)) (leaf 0x19a32462885)) (.fork (leaf 0xe21b434851) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1822844c891) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x141e7c284)) (leaf 0x1722d454899)) (.fork (leaf 0xde1a433863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237450861)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x112a23)) (.fork (leaf 0x1622a452829) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 34 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12263d272)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf21842c819) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c4688b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1de1c43786b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ae2644b887) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x18ff1862e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b886))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ce2a453887) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12d653278)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfe1842f84f) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xf21a432829) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ce38c51863)) (.fork (leaf 0x17627c4d81b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0x14621441803) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 32 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118e2a26c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xea15429845) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xd20e414827) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x3105209411822042804) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434849) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744d895) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x12f65727a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be1fc2f857) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17aeee2a4)) (leaf 0x1d232463889)) (.fork (leaf 0x108175) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x124e42274)) (leaf 0x1822c4578ad)) (.fork (leaf 0x109159) (leaf 0x1fe3ec6f87f))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a23445885) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x161ebc296)) (leaf 0x20230458841)) (.fork (leaf 0x1de1c43784f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f899) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1a432863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x16e25c43817) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2bd)) (leaf 0x1da344668c5)) (.fork (leaf 0x104a07) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(start h 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x11ee36270)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf21642b819) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15222442809) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x13466127c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c21842e851) (leaf 0xf3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x13a25442815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x188f0a2ac)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f21e43a869) (leaf 0x11a884))) (.fork (.fork (leaf 0xda14426845) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ca2d452885) (leaf 0x108e0a412)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x129e4c496)) (leaf 0x1121b1)) (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f236464859)) (.fork (leaf 0x13e23c4580f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x16ced229c)) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x145683286)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xce18c23827) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc38841) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 31 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x11c63126e)) (leaf 0x1622b45288d)) (.fork (leaf 0xae14c23817) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c69853)) (.fork (leaf 0x18e29c47887) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15369f28e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61bc35863) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13165b4b4)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2e851) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x181efc5f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x16a2a452885) (leaf 0x106605408)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13b8c6)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf616c2981b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2344280d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14d8ea)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c437851) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1428d4)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xca18c22825) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c2374688a1)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xa213424811) (leaf 0x10d1f7)) (.fork (leaf 0x1622a452889) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x12163b272)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc216424819) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69897)) (.fork (leaf 0x115189) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14a864)) (leaf 0x1822fc588a1)) (.fork (leaf 0xfe1c43786b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d2394648a9)) (.fork (leaf 0x1be2844f88f) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x158900)) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e434839) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12ce52278)) (leaf 0x1762d459833)) (.fork (leaf 0xfe1842f857) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a22844888f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1736df2a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x149e8c288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a432849) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x14622c42883) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 32 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11a62d26e)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xd20e418829) (leaf 0x1181d1)) (.fork (leaf 0x14e23c44887) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x150e9a28c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10c169) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1306594b0)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x54028))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e6f52a6)) (leaf 0x1d232462849)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x105603404)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x126645274)) (leaf 0x1622b454891)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x15a27446885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x164ec2298)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc36851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13e6754e8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xda19431845) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c68861)) (.fork (leaf 0x1b22644b895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3346288d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11c888))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 52] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 36 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 40 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x11fe38270)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xf21642a849) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x157ea854e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21b42682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13f84e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x380400610bc16028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3846f8db)) (.fork (leaf 0x10f195) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x18bf102ae)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f22043c859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15229c51827) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13c8c8)) (leaf 0x16e2d459893)) (.fork (leaf 0x10315d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1141d9)) (.fork (leaf 0x1622444788d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x16fed85ae)) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1141a1) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1448d8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1762744d893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e438841) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d45c879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(inc h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 47 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11de34270)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21842c857) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235469895)) (.fork (leaf 0x15226444885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1546a1540)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xd618c2582b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13365f27c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xc217c28821) (leaf 0x64048))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1857032aa)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2b452885) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x128e4a492)) (leaf 0x1822c454831)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23846c899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14e86c)) (leaf 0x1ca32462845)) (.fork (leaf 0x1e22043886d) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1c230450899) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x142e7e284)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x1b22844c819) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f7)) (.fork (leaf 0x1d22a452829) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 60 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x12363f272)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623c45883) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x1de1c437867) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1408d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x108139) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x16e2644b817) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2b5)) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e29c51827) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12de54278)) (leaf 0x10f1b3)) (.fork (leaf 0xfe1842f81f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a625449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1776e72a2)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1c629c51883) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x14c69128a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21c434849) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17626c4581b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c234464891)) (.fork (leaf 0x111183) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d62b45588b) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(start h 2 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11862926c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xba15429815) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x720a413809) (leaf 0x1e238468851)) (.fork (leaf 0x18a25444885) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a424829) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11519b) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13d8ca)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a6ed2a4)) (leaf 0x1b232463889)) (.fork (leaf 0x102175) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x124641274)) (leaf 0x1622bc568a9)) (.fork (leaf 0x104159) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1616bb296)) (leaf 0x1822c450841)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1822844f899) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xda1a432863) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x16e27c4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2bb)) (leaf 0x1da3346588d)) (.fork (leaf 0x102a03) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 29 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x11e635468)) (leaf 0x1da2b45282d)) (.fork (leaf 0xb215c24819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1566a5290)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x133e604be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc21742c821) (leaf 0x73))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2744a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1887092ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f21e43b839) (leaf 0x11a804))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023c458871)) (.fork (leaf 0x15a29442825) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x129e4c276)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f236464899)) (.fork (leaf 0x11718d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x16c6d129c)) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a428831) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c230450821) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x144e82286)) (leaf 0x1822e454899)) (.fork (leaf 0xee19c31827) (leaf 0x420740c815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021fc38861) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023e47b879)) (.fork (leaf 0x1d22c454829) (leaf 0x112e1e26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(prev h 31 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 34 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11be3026e)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xbe15c29817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1aa34c49853)) (.fork (leaf 0x14e25c47887) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744a81d) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13165b27a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15f) (leaf 0x5b036))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a885) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x181efc2a8)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x119882))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4748d1)) (.fork (leaf 0x15a2a452825) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13b846)) (leaf 0x1822c456891)) (.fork (leaf 0xb614c2581b) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235464899)) (.fork (leaf 0x19a2b446885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x14d86a)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21bc28831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c23045089d) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x142854)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b819) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3344684d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1d22a453829) (leaf 0x10f617268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 30 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x120e3a272)) (leaf 0x1622bc5588f)) (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x113189) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15b6af55c)) (leaf 0x118a2f)) (.fork (leaf 0xda1942682d) (leaf 0x1021e430859))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x136e6627e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x158880)) (leaf 0x1d63346588b)) (.fork (leaf 0x1f21e434859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e2a453887) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12c6514a0)) (leaf 0x1762d459893)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1622844888f) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1508f0)) (leaf 0x19231c43847)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1005f925e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x14968b288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21c434865) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x14621c42883) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 32 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 48 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 35 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119e2c26e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1520e414825) (leaf 0x1101d1)) (.fork (leaf 0x12e23c44887) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13065927a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17def42a6)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16a29451885) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x125e44274)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14c8e8)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21bc36869) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844e899) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13de744e6)) (leaf 0x1722dc54899)) (.fork (leaf 0xea1b432863) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 30 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 84] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x11f63746c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc21642a819) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x19226444809) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21b43282d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x134e624c2)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x380400610b816028020) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1578fe)) (leaf 0x19e3346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15229c51887) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13c848)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16fed829e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e21c428831) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1101a1) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x144858)) (leaf 0x1f22e44c839)) (.fork (leaf 0xe21a433829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e438861) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023e47a879)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 31 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11d633270)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b849) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444887) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1546a128e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf61ac3184b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x132e5e27c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2c821) (leaf 0xc3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2644a885) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x106a0b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1e23b458871)) (.fork (leaf 0x1ca2a452885) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x128e4a276)) (leaf 0x1e2304588a9)) (.fork (leaf 0xba16c2681d) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c236464859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1696cb29a)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c436851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844c891) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14267d284)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31847) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c236450861)) (.fork (leaf 0x1b22844c889) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f7)) (.fork (leaf 0x1d22a452889) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 31 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x122e3e272)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c4688b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1c437867) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x140850)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1c619431823) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2b3)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ce2a453827) (leaf 0x10be10266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12d6534a4)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4a893) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x176ee62a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219424829) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c51863)) (.fork (leaf 0x17626c4981b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e2384688c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762b45582b) (leaf 0x11662526c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 32 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(start h 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 35 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13783e)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xaa14c22815) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x720c414825) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3105208c11021441004) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x14f69728c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21a424829) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12fe5827a)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x42004))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x153876)) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a175) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15229451885) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x124e42482)) (leaf 0x1822c4578a9)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64899)) (.fork (leaf 0x15a2744688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1626bd296)) (leaf 0x20230450841)) (.fork (leaf 0x1de1c43782f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1c23045089f) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13be70280)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431845) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2bf)) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 28] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 33 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 50 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee3646a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec768dd))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a44c889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1346614c0)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e821) (leaf 0x7e07c))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x10f1dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x188f0a612)) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a64d276)) (leaf 0x1131b1)) (.fork (leaf 0xba1542681d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23244c859)) (.fork (leaf 0x19e23c4580f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14f86e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021c428831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x145e84286)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21c434867) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3605009912c25044018) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043f871) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x11361f43c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 31 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x138840)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xee15c29817) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae34c49853)) (.fork (leaf 0x15222443885) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x153ea028e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xde1ac3184b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13e84c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x60040))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x15587a)) (leaf 0x1d234464849)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b474871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x128649276)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1686c929a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c437831) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e821) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x14167b284)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237468861)) (.fork (leaf 0x1b22844c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1101f7)) (.fork (leaf 0x1d22c4548a5) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x121e3c272)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x10612b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13623c4688b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x17e27c4d88f) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e2644b887) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x18ff182b0)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e42c839) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a453827) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12ce524a2)) (leaf 0x16a2cc51893)) (.fork (leaf 0x1be1842f857) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a22c44888f) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x173ee02a0)) (leaf 0x1ce35c63887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14585a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21a432829) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62744d81b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c234466851)) (.fork (leaf 0x12621441803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2ac5182b) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 32 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 35 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11ae2e26e)) (leaf 0x1131ab)) (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x1520e418829) (leaf 0x1ae35469853)) (.fork (leaf 0x18e23c44887) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1b435863) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422744a88d) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x130e5a27a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10815f) (leaf 0x5602c))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x154878)) (leaf 0x19231444849)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15a2a452885) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x126e46274)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646a899)) (.fork (leaf 0x19a27446885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1656c3298)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21bc36831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13ee764ea)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda19431825) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1da3346288d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c4548a7) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 40 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11fe3846e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215424819) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x3103205409011221842008) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15a6ad558)) (leaf 0x1101bf)) (.fork (leaf 0x1da1c43684d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x13f8ce)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x380400610bc17028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x18c7112ae)) (leaf 0x1b63346588b)) (.fork (leaf 0x1f22043c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x12be50278)) (leaf 0x16e2d459833)) (.fork (leaf 0x10915d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22444788d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1706d929e)) (leaf 0x1ae32463847)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a1) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x148689288)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21a433829) (leaf 0x820e410819))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a26c4981b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e430841) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e45c879)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 48 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x11de34466)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21642b819) (leaf 0x1181fb))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba354698c5)) (.fork (leaf 0x19226444885) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x148860)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13365f4bc)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c21842f821) (leaf 0x6604c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746689d)) (.fork (leaf 0x13225442815) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15687c)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x10614b) (leaf 0x1e23a468871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x132834)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x12964b276)) (leaf 0x1e230458831)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23846c859)) (.fork (leaf 0x10e18d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14e8ec)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436851) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844c821) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x143856)) (leaf 0x1722d44c839)) (.fork (leaf 0xde19c31847) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238468861)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3c861) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1d22c454889) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(prev h 31 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x13a844)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c4788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14b866)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021e438869))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a464869)) (.fork (leaf 0x14227c4e899) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x139e6c280)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c619c31823) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10b139) (leaf 0x10d1df)) (.fork (leaf 0x1ae2644b817) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2b7)) (leaf 0x1da334658c5)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x10c611420)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12de544a6)) (leaf 0x1111b3)) (.fork (leaf 0x1be1fc3085f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x152874)) (leaf 0x19231c62889)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19216428849) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x14ce9228a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x10113f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c234464851)) (.fork (leaf 0x12a23444885) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2ac4582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 39 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(start h 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x576740815d9d8e0576762815d9bea05766fb815d82ae05763838c8a803f047c00fc01f1d85047e75a811f823e3ada00fc01f02bb056c0aec02102bb3ac40aeceb302bb3a6c0aece9d02bb05740b1ce4102c739840b1c09d02c73a4c0b0ce8102c333e4741409d813a39e20aece9d02bb3a6c0aece3719cd00860ad80218042391a0adc15b02bb054c718415b82b605760a78e2082b705440adc15d1c21007e0a6801e82a305340a8c1511bfd05360a6815b82be37aa0a6c14d02b704640adc14902b737540adcdd702b7372c0adcdcd02b736f40adcda902b7368c0adccc11b49007e00f815b82a2056e0ae815b8042056e0a9815b829e056e74c815b813a056e73c815b9d2e056e741815b9d02056e6ff815b9c22056e710815b9c62056e723815b9cc2056e720815b9c86056e71b815b9c5e056e70f815b9c1e056e6fe815b9bea056e6fb815b82b605863858c8a813b008404ec14d013b057c04ec151013b057404ec14f013b054c04ec027013b02740b0c14b02c339140b0cdd502c3397c0b0cdeb02c339ec0b0cdff02c3396c0b0ce1102c339040b0ce211c610086010816182a638ca010c02102c3053c711402182ba00860108e1282bb05440aec15d1c0505460a8816182be37b20a8c14d02a305446ed414d823205360a68dbe823336dc08cc1191b71052e0a58e66803f007c0b0c15302c3053c0b0c02102c305740b0c15f02c305440b0ce7d02c339fc0b0ce6702c3009c0b0ce5f02c302740b0ce4502c338cc0b0ce2302c3384c0b0ce0302c337b40b0cdd90297372c0a5cccd1b990276733809d9c6e3392013ce67004f3934013cceb1c9d007e013801f82ba007e010801f82a6007e0a7801f82be007e0a6801f9cc6007e732801f9c9a007e727801f813a007e6f6801f9c06007e709801f9c46007e719801f9c8e007e718801f9c42007e708801f9bfe007e6f5801f803e052e6df814b9baa052e6e686ca803f36dc00fc01f1b7102760a8809d829a02766ec809d9bb602766e6809d9b7e027604e8db8804f052c013c153004f053c013c021004f0574013c15f004f0544013c14d004f0524013ce49004f392c013ce37004f38cc013ce23004f384c013ce01004f380c013cdf5004f37b4013cdd9004f376c013cdcb004f3704013c02702c3368c6d4415d82be05760ae8dee82bf378c0afc11b1bc9052e0a9814b829638d20a9ce2702a7000c714414b829e052e0a58e24829f385c0a7c11d1c31052e010814b82963852010c16100430574010ce050043381c010cdf5004337bc010cde3004300846f2414b8296053e0b08e088297053c0a5c14b1be5053e0a9814f829e37820a9c15f02a7054c6e4415f82c6057e0af8db482c7471c0b1d1c51b4105860a5816182ba37c20a5c14f0297052c6ef414f82a6053e0a78dc682a7057c0a9c1531b65057e8e2815fa386367a0aec14b02bb05446ee414b829e052e0a58dc4829f054c0a7c14f1b61054e8e18153a38236720a8c14b02a305346e1414b829e052e0a58dae829f47040a7d1bf1b3505360a5814d829236b20a5d1bf029746f46cc4149a37a05268dd8d96828f45f40a3cca322f1002e005903c825f002c81d412d801640e2095d0370017326481840098012002e69e800a82530024094cd3b0015001e00480079a72002a002c005000f34c40034127800a049e6978006824b0014092cd2d000d048e00481239a02002a001c0050007338400340018002000e66e800282430004090ccdb0005047e000811f99b2000a08ec001023b335c001411b8002046e66780028233000408cccc90005045e6528117993632d208acca3022b326465941139936044e6528cb082233264088cca3195d043e5ab800a821b2d54005410b96a6002a084cb4b0015041e58c800a82072c5c00540ff9626002a07ecb0f001503ee586800a81f32c2400540f79606002a07acb01001503ce57f800a81e32bf400540ef801603be57c800881db002c076caf5001103ae00580eb95e60022074ca7b000d038e53c800681c329d400340df94e6001a06eca71000d036e537800681af28ec00340d59472001a069ca37000d034651a8006819f28cc00340cd9462001a065ca2b000d03265148006818f288400340c5943e001a061c0070187286400240bf800e02fe50a8004817b278400140bb8f02002a05cc77f001502de3bc800a816b1ddc00540b38ee6002a058c771001502be33f8006815719e400340a78cee000a04fc6410005027630580028137146400440998a2e002204bc5130011024e28780088123138c004408f89c20022046c4df0011022626c8008810f133400440858012021625f800a81070024041c4bb00150206228800480ff1134002407d888e001203dc411000901e6205800480ef1014002407587fa0012039c3c7000101c61e2800080df0efc000406d84ea0002032c2710001018e137800080b7071c0044059838a002202bc1c3001101560e08008809f06fc004404d837a0022025c1bb001101260dc8008808f0634000404583160002021c183000101060678004807f0334002403d818e001201dc0c3000900d60008035816a000a016c001005b02cc001402b810e0002014c085000100960408000804701fc000402180fa000200fc04b000100660218000802f00fc0004013807a0002008c03b0001) (ReplayFast.packedGroup 6 0xcc6434287850e439a146c28721d104a60949146850f437c143c12721c104a689f812982524502141c2e90507324c141c2e905070b94141c2ed05073254141c8691169095e12b90fe84ff095c880427da21e09f623f911084f3459c13cc54322d109de00384d684eb14ec13ac535022909ce4848c9484e32a8c653426f8aee09be684857084db3284136c3d904db178c257426b93da2b8a134c1f704d32fcc134c0fd04d32cb408b42118b7a0846653821196f2084663a821084b720ac6474259950a0966547811284af43dc12bc00521f109565dc8c90840b20141024253994e094e548825196f230b2125cab30225091e1418c8c848b315465442439922090e4348892847f039c11fc69b047f1a5411fc175046b0284643423394c608ce5348233993a08c61f084aa845f21a444940db812a036e0458caa817f0b9405fcca9017f0b8c05fcc93017f2efc05fc2e7017f08bc05fcbab017f317405fc30d017f08d405fc23f017f323405fc0bf01b70ac45fc40c3811e045205fc243017f2cc405fcc9d017f10dc05fc0f1017f32a405fcbab017f324c05fcbbf017f091405fc233017f32a405fcc5d017f02fc061c0c301b708c406d424598ba09165d58245992609165df8245834e09166458245846609166018245951630e2121c243048b069c122cc8b0d29090e65482439926090e5df824398ba090e5d5824397f6090e5ff82439a6a090e52e82438466036e65480db9806036e06d824398aa090e55c809c81b732a406dcc0301b7315406dcab901b7036c121c4b1048730e4121cd2704872dc464f42418516323211fcca1047f32a411fcc5d047f2eac11fcc93047f2efc11fc23f04832fe452e423f8562323211ac22f046b0b9c11ac2e3046b0b9411ac235047f0ac4646423789fa08da118cca904633174118ca4d046108f65bd823d8a5e327a11cc0970473026c2ba41a9835208e63a78c8a846b0c3411acca9046b317411acbab046b324c11acbbf046b2fe411acbfb046b08d411cc239047b0a2c6464239995208e662e8239992608e65df823998ae08e607d82399af208e664e8239991a08e6284823994ba08e66508239847208f608b823d90d608f645a86cc84772ab40894239970608e65c4823787c215ba11acc93046b2efc11acbab046b317411acbf9046b300c119cc9304672954119ca490467044c119c86d04671abc45a4231822608c6556823198063152117c8d5045f230c117cc97045f0b8c649422d85c608b6178818084570a042b642278fea089e3fe8116844727fc111c3eb194108865e482219782088664982218b2a32a210fc79f043f1e2408b421b994e08465d58c34841f30d4653420d95ca32820edcc8f03b7076c12e420b843a082e111811484133254104cc0d04131bfc48442078bb232a2102c80b040b087c102c117040b04a408a42038852080e20e81108403019c100cc870d3507fe2eb8ca883fb0a8c64941fb992e07ee3af89488357069c0d5c1ab03f3252464b41f797f207de6c28bf683d70e4464e41dfa36e47220adc15b217107760ad90b683a3056c85a412182423dca0e4c1211ee1071e0908f6e838b04847b641c382423daa0e0c1211ed1007e00f8efc82ab055477441bf82aa3b9a0dec1551dc906ee0aa8ee283730554770411f823e3b020dbc11f1d7d06d608f8ebc8367047c75d41b1823e3ae2010c0211d5d06be0108eac82a3054474841ad82a23a3a0a6c14d1cb1068e0a68e5682bb057471e41a182ba38ea0a9c1531c59066e0a98e2a829f053c70e4197829e386a056c0ad1c1902a60548dfa832b02a46fc415f82be37a20c9c15f1bcd046608c8dbc832304646dd4149829236aa0c7c1491b5106368dd8d94831732946084189994a21ea0c3cc990731031e06381879506044a0c2cca1030b2b8c0c2cae5030b031c0c2cd810225060e6438183805e060e65b80308303253c64b40398072321a0b9c8d502e72eac5fd417191ba05c65d58bf280f312ac03cc079095d05be64e816f866e05be1e8838682db3014618416b84fa09720b4c53902d314f408a415ba15a056e00090ae82433d94090c1211ecd02762568ca080430544010ce950043008404e4151829a05460ad81508043056c010c0211cc105360ae814d829a38fa0adc14d02b7056c721415d9c6e039e073815d99161a62073c0e702bb321c34f41519cba054673a81519cee05460138e56829b05340a8c1531c5d05360a68151829e387a0a6c0ad029b054470740ad815202b60a68dfc815337d4054cdf7014b0294054cc8b01531944054c6590153321c054c0a9191d029605280ad815a0576643815d8caa323a00fc155003f007c77541559dba05560918ede803f007c0aac02102ab3b640aacec702ab05940aac15502bb39e40aece5f02bb393c3644155823e055600f8155829a05560a88155829e05560ad815582a6055676c815582ca055676d81559d8205560b181559d5a0556749815582ba05566fe81559c1e05560aa81699c3e05a67178e4282cb3b1c0b2cec502cb399c67941639d8e058e76281639d36058e67f8e9c82ab05340aac15102ab053c0aac15302ab3b1c0aacec502ab3a4c0aace9502ab3a040aace8302ab39d40aace5d02ab05740aacdfd02ab383c0aace1f02ab38bc0aace3f02ab38dc0aac15502c71c14645415d9d06)) (q (ReplayFast.packedGroup 6 0xfc645c8c9287df22dc64943ed9166324a1f4c89319210f965738ca087c72bb465043df95d232821eecc2d194d000600089e487af049c51e43d5933e32721e8c5d519510f362e88ca88797176c65443c793b6327a1e2c9a51939001e0038b0a823b30bc65340c1823a0302131c263191d099e1338c8e84bb0974647407980f232820bcc179191505ee0bd8c8a82fb05f464543c389563282092c12508110f062598ca0876b0ed464f417782ee322a1dfcae3194100de01b8c86805f00bc64343bd93463272114c99d193908164d08c9c8217266c64e40b7821602da081c229040901fe653807f98e601fe5d58c2c80fb01f403fc07f065902de08180b687770f6425541198232374a1dcc1191ba10dfe1bf8f78876f0dfc7bd43b386fe3df21bec37d1fa90ec61be8fd6875f3fe47fe43ad9ff23ffa173c2e720190eae173900e87530dfc7bf43a786fe3e021d1c37d1fb10e7e1be8fda873b0df47ee439b9ff240021cccff920050e5e7fc9004872b0b9c808439385ce404a1bcc37921b50e461bc90dc86ef0ddc885438f86ee44321bac37522790dce1b99150801300248ad438d86fe3e0a1c5c2e720290dbe1b7919c8043008477d436d86da46121b5c36b2319007e00f8f14871321541c4c8570ad90e1e40083878fee045a1c2ca5d070b233c5fc42d586460b521c1c029195502be64880af912602ba175c2a3192509861308c8e816f02dc08b423196d2327a0d7cca1035f069c118418f99221a320b2c2eb02cb24ac6494163975632420afc4af1941055603e8155810205f20a5c827191d0526370814981ce05260d481499aa60b0a0a2cca1028b12cc0a2cd2b0961047e0a281108153047c738401f803e00860aa8021804202a60a680a982ba02a60a980a9829e02a605680a9815205260af8149823205266e881499b9a052664681498292052e643814b80d2372a0a4c021029305340a4c15d0293054c0a4c14f029302b40a4c0a90293057c0a4c119029337440a4cdcd029318846e54021829200860a880218042052e76a814b82ca39c20a4c02102933b5c0a4c1b702933b540a4c1631d51047e08f8149804e05260d18e72823f052c08fc119023f374408fc15f023f02a408fc0ad023f053c08fc153023f057408fc0271ca5046608c811f8292047e0c6811f9b26047e6c8811f831e047e6d1811f99763692010c11f004300840d7c1ad035f3a0c0d7ce81035f06bc1c1ce9b070733e474e437f991a0dfe7ba837f851e3dda1becc9106fb237c7e842e786fa0b9e64a82e786fe0b9e64b82e7a0120b9e173900686fb0df41c1cca9070740241c1c929200d0dfe804837f85f2401a1bed00906fb0bb48034379a1a60de609290d486ef0ddc1bccc9f06f30de41becca106fb329c1beca9122090dde1bb837d99160df6882837d88d2440a1bcc37706f3322c1bcd10506f311948814377a20a0dde138910286eb44d41bac007226d0dce8a5837386ae4522004d153001300248aa436f994e0dbe8cb836fa3320dbe1b78371981e32521b7d19906df0c1c8cb436da2fe0db68c0836d975a329a1b5d18706d708848c4436988ca0c6a1b3c11506cf09d41b3c4eb0add0d9613a820682eb17ac0bac5b7095501d6645807582f201d60ba807599be01d62558075895e01d603c807580ea0d96040811086c740fc1b1c95b20810d865d58bf886bf22d464943318662325a1aec00502250a76437829d853a324a1adc1cd06b7076413a4359a35646ba156c96d055b259c15642d782760b5e0a2820283eb0b5c64a41e183ca07860f08caa83cf079c0fac1f502290bf61ee82fc86533934194c6bd1c9d02262b88089811215b2132cc8f04cb0ca413243578a0a0d5e59f8c9c86ab11641aac45f02210d4e61b8ca683d70e240f5ccbf03d50d460af80a8869f17ac1a7c43309550d3681f834d92ca410219dc41b01390cd6257833589560cd6213832686671abc199c6bb0225097e12f83339a26099a18dcc31194d0be617c831a865f30cc653432d993e0cb61d8832d998e0eda194cc8f06533314130432788e20c9e23a8110864b0284192c1cd04b90c8e09c832382820442190ca5d064308845fc41ed93de07b65918ba483c707b40f1c1e302290c7e64b831f8ebe0c7e4a688d285f30bc417cc91719290bb617682f985f20c7e64b831b923e324a18ccca70633301418ccc5d04350c5e6388bfc8623291c188ca530225032665080c995ce03260648ae2861f24544a6430d99160c36051817686170eb464f430988fa32aa183c307061316f46544307980e329a180c4b119410bfe01d82ff997e00e201dcc87007700ec17fc03f006105fe0bf8c8a85fb27e464f42f585163232179c86905e721bc179c2d519290b8e5bc82e3850a323a0b5cc8f02d7073c0b542db90aa0b6e42f82db991e0b6e64682d9839e0972168cc9f05a30d0c1d642cd814a0b3605182cd852e327a165cc9f05970f44164c33707590b1e52582c7947e044a162cb3717e50b0e0ba8c8a857f0e1c64e42bd970a0af65c1811685772e2415dcb8b022d0ae64fd82b993fe15b215acc97056b3214159c85512910ab642282ad90a632b2152c3d30ad9074e0e98c8c853f0bb414fc2e5053f09cc14fc86919290a6613a8574852f323c14bcb6f052f2154413429583960a560ea82748523321c148ccc70067) (q (ReplayFast.packedGroup 6 0x372c205c0691b990ece7c283b3853a3e1a1d8c3b1194108061ab8201966e080611d8201840232720f7cf0103df07bc77f423b9a06084a082cab10475040608281018202044215dc1230575050e741814382863a021d8c3df076335ec10642c98592327a1b8cbc702250b1659382c59662045a13bcbaf04ef2cc413bc957000d07c688781f1829e44420ddcbf3037703f45fc41b394c60b120a7cabb084504660dd81198232053e0da814f85ce053e77b814f8366053e0de814f9e42053e1b5814f86e6053e1d8814f837e053e77c814f9e1a053e793814f8042053e00f814f9e26053e794814f8242053e7a1814f86ee053e1d9814f829e07c679f81f186ea07c67cc81f19f2a07c61b881f19f5e07c67d581f19f4e07c61cc81f1872607c61c781f1871607c61cb81f1838207c60dc81f1836207c61db81f1873e07c61ce81f1873607c682681f1a09607c682481f1a0c607c682f81f1a0b607c683c81f1a0ea07c683881f1875607c684881f1a11a10820f4c34504ed04c66508131860204c6690815e80833284020c047008304c4205403d808200f601e82a083c302540f0c1e103d304540f4c1f103d307a406d4431977610c65938bf4885f2c9c217cbc517ed10b619e811088472ae40894407a0ca101e8308407880e108a1f9c2ab1925040e08183f288572c84212cbbb17fd108e83c8423a0ea108e8478423a11610861d48421874e10868628421a18610862048421875a10868938008883f0aac64643f390d20fca20ccca1082f0f841a74415991a105668582128827019c643406980d2104e3108c8688230364208c0e50221102e101830087cf08341f3c0cf03090ae615c81a187ce3272095c1a102550e2e7d1838a86fb3e8c1be419383263e2a0c8c1911f150dc60c98f9086db3c7479b436b9e3a3cf21a8cef31e0906f67798f0a82a7054c0de415d82a605720a7c14f0327064c12bc37104af0db40ddc36b03770d440d9c1b3037508ce52e8232836705340d941198232102a056c25701590dbe12b836e8153095c054440f84ae102a0a7c257029d064e12b819286e3095c1b8436d84ae0db21b5c25706d50d4612b83508377095c0dd41b384ae06ca143c257050d053612b814c84ff095c13f41a384ae068a206cbd910fd0e8660b8c14860b0c1424941518a920e82054c0a902a1102e0548e8a84ff02a413f41a38346102a1b7c1a306dd0a1e1438e86815b02b4743427f84fe3a32205c2871d190dbe0568e8c829b02b40a641c786de4692094d16f025100260049164838b071c0e24409838e446a0add09502b50eae84a83aa880f424c1d543b9a0d241f21dbd06720f90e8e834907e8017002c82743978746413a0e1c39703850e661cb8398872b0e541cc43b39f3a3eca1bccf9b1f650a367cd8fb482433d2409041b79e920de200fc01f1e5906b60d681b682a3054414643b1835a0a3213fc27f1cd902b60568e6c850f02b414343afa35246ba0c6cda50319051e6d28146838b071488e43ad838a445a056c0ad1ca502a605680a884ff02b413f436fa3260dba094d177025100268958008838f43240e3415ba156056a1d5d0a902b5077685381dc875342940ee41d1a14607421d3d0a103a1002e817800a874740b4005412fa05604ba1cfd029025d04b6813812c873b4094096412ba04604aa1cdd0210255070e7fb81c287333fd40e141c19fe207020dccfed037106c67f481b083433f940d043979f9e0e721cacfcd07390e4e7e5839e87233f241cf438f9f8e0e8a1c6cfc507450e2e7e183b086ff3f041d8437d9f7a0df20a7c14f1f1904867b0812086f33d8c090419b9ebe066a1bbcf5d0335065e7ad819686eb3d640cb41959eae06521b9cf550329064e1b9819283233d440c9414f829e06421b9cf53029f053c79a43719e72053e0a78f1a86db3c7c0a7c14f1e050dae783814f829e3bc21a8c14f1de906fe76981be837b3b440de42e79d9e06f20ddc2e70375057676581ba829f053c0ae42e7829e3b320dbceab036d0a3675481b6836b3a940da41b3851a06ca0a9cea10365053e0a78152851b3a8c0a7c14f1d0905360a78e888153053405441a3834602a20a7c14f1cd50a1e737814f829e394213fc14f1ca9046608c835084af0ee41a841dfa366077a0e4d1b503bd06366c8818c828f364c0c6412986d604a60a3836c80130024094c373025304a40e4d13306e9071e0e3838e838b07141bb41c7838e09fa0e2c1c504ad071e0e390f4838b071487941c7838e0a320e2c1c5050d071e8688390838b433c1bc41c3872e0e2a0e0c399072506e61cd839483630eb41d541a1875e0b9a090c1210719066e0e483a6832f071c1d44195838a0eca0c9c1c3076d06461bf81919e9e07020aecec90371054e74f81b0815b02b40ae414f829e0682056c0ad02a5053e0c8819a815b02b40a74191832e06467058191832a06466e78192831b06440c6c18d1b4d0c1e1838370880b10dc202ca67193901d603a8ca0866b0cd4650423384663282192c325191d0b3605082cc88070c3c64b431f834e0c7a117c22f192105560aa8c8a84bf097c6474291852200e2169c2d319290b3e1678c9485430a846494401929a325a1ffc82d191d0ff64148c8e87f720ac64743f9920e32521fbcc5119510fd66278ca8806300c46434213842632321f9c90b1929) (ReplayFast.packedGroup 6 0xe16252838598ba0e16224838584de0e162b6838599520e1664e838586ae0e1627b838584ea0e160918385888a0e16475838585460e166498385978a0e165318bf682c72dac0b1cb7d02c732340b1c34702c706b40b1c163070b115c1c2c5f1070b17941c2cca1070b0e146544499991a12665b5849996fa12661a38499835a12660b1849988ae12662f88499994212662f2849999520e16151838599260e1222bcc8d08af115c24cc499095332a4254cbbf09530a8c649449988ae1266646849996d612661458499868e12665be84998ada126627b849984de126613a8499824612662228499978a12661518c9288af323422bcb6b08af0a2c22bc34708af2df422bc56d08af0d5c22bc16308af06b422bc8eb17f5112e22b844b88e2057a03ecca100fb327c03ec07d09310d864618360868f2de41a3cc9f068f0f641a3cca1068f31cc2254339868e0ce619c8c868013449c004444b895a112e649844b96f2112e64f844b87b2112e650844b87a6112e64e844b991a112e5b0844b8562112e0b1844b94ae112e22584a9964e12a664884a9843e12a2256c2a31919129e64884a7894e045a255cbc317fd02ae05586e0887b324421ecbab087b05c421ec8dd08790ece7c283b39f0e0ece1d984ab90ea325221ec43d07d112a664884a9889612a646184a9858a12a643583e8894f087c253c87107d106b614581ad8bda06b2252cc73094b17c465044a3a2e6128e13c812889434154250c96f20a50406358810086bb039c1aec69506bb08fc1aec23506bb0d740bf409d9942027620e809d88ea0272104cc95041321a41044089864a0226044826089371184161435d88be0c8a080c6bf02030d74080449988ae057a24bc91d192511ee488847b922a11ee649847b8b1e32a2237c52908df13cc2b6445d8ade11762b6845d8a5209d20c2c23d0ad902ae0558185830a0832205c9fb07cd026e027809a880f0bb4203c2e908010dbe27f8c8c812f099c04bc09704b90bf617e836f93ea0f0a12bc47b04af11bc203411988ba046623d81198816046623781188243102c090c45d04ad007e00f8120836f007c0db40ad881602b2143c40b06dd06fe2058286829b102c0a640278816009a0dec45d037902a605481be881f102c20741c588f607121a8c45d06a100262378008875b11ec1d641938816064e22e81928927117477b449188ba3be2010c0211e2508c623082318462119204bc0970923016408a446588ca0f72246c0e102250226044856c84d73284135ca9104d511ae5b5846b88d609720ebc7a303af075c643422d85da08b6654822d923a08b648a822d992608b61168c94890f27bc243c9f30ad912165248485919e12165e381f6862f2c8418bcbc3062d120e14580c387b206b204dc09b018512066398ca685070ccc141c11305072f1c1414071a10601c64da9080804b00c4012c183004b00946554017802e01c60388caa835b13fc2b64161981a0c6a00fc021003f007c78c40a9881602a605481619d3a058674d816182c206b2233d09708cf119c84c447ba1d611ee876847b88f6120652f8ca088f743ac23dc40521d911be8af846f847a4572010c02108bb1174237cc8708df3234237ceef08df075c776445d88ba11be647846f9dde11be3d18eec88bb3bb422ec1d31ddd102e2058c8c835b103c0d643398672117622e8c9c88a702942294385977e0e121b2ce4d06cb0404727434187a609fa11ec23d194d09fe13f8c9e85ab40fc16ac34120810b2616a8c9484ff028c16441a386ca32a2013c1a3004f009c13f446d990e11b619b802e877f32841dfc75d077d11ae5b68ca68573328415cc75d0571116e1dd8ca08027004c65543bb88c20eea228c4fd08a30f842b642b9857215b20b2cbfb02cb35e45fc40f785da0592078c0f101ed0ae665082b985720efa204c4f908b5022604484098ae210262798450854b13f41524169a2d205a60b49166880f4194203d079080f423c203c3a9080f0eac203d0c5080f1024203c40708d70024235d04908d7449c235c39b08d70eb4235c1b108d7430c235c37f08d70e9c235cfa708d7422c235cf8f08d741d4235c37308d7417c235cf3b08d74154235d05308d725c421142bba17a0aee11190ba82d30aec0b44469a0aa11a668f9052868f40fc1a3c347208111060d884419e7611061bf844188823e9a233d08308cf34948404463820a0f9222ed03f08bb257c820416d82da329a22dc4ef02291156052845584e2114a227c44f194d0936647824d849a11560a584538e420b0a228c09b0229113e602832e84e309c4227ca97089f2a84227cc8b089f3284227c461193d1136093811288972fcc225cd6f17f9112628182a4888f329c223cc05041d0936052824d849a052a1d0c3a1031511165b0844596e6045a0b2c1651951079e78081e783ce3bfa221cca908870b9464a444186e63e3a19cd03f06730ce482042259e6608961128f30887f302c21fcb5f041d03a60748112887b21c4162424790ae091e1238c8e8877322c21dc32302f508fe11f843b8d2a322a21cc80b0873201408b40f781ee2fca0f5c1eb19390ec665083b1820a0ec20b7c06702dd06160688184886f0bb465444239e66108e1c38f30844f1924113c22707f90cae19581f888433284210c9f507cd08d634a82358d3608d611a8c8a8817)))) (q (q (ReplayFast.packedGroup 6 0x54e653815398ea054e1ee8153841e054e23b815381be054e6008153992204be10f812d815e04b6350811282571d74095cca1025710cc095ca6902573564095cc75025706ec095cbab1921002e64e800b8eba002e650800b80f6002e690800b8e96002e645800b994e002e5bc800b993e002e230800b96f2002e5be800b9916002e13f800b888e321a001cc9d00071d74001cca1000701ec001cd2100071d2c001cc8b0007329c001c00300172df4005cb790017327c005c461001709fc005c447190d000e3ae80039942000e3a580039916000e653800398ea000e001800b88ca002e5d58c908007329c001c00300172eac64840038e96000e3ae80038ebe000e6ac800380f6000e5348003993a000e65080038866000e69080038836000e2138003991a000e001800b886a002e733800ba31e002e836800b9d3a002e653800b98ea002e0e4800ba33e002e1ee800b841e002e1a3800b81be002e1ac800b8016071a090c13702f903ce052817c8017302c005cbf300172fe4005c1bb00170714005cca1001709f4005d0bb00173b14005c0a900171244005c02100174484005cc9100173e7c005c447001705e4005c3b30017087c005cb2d001703cc005cf19001708bc005c3e9001702bc005c4a300174104005cf290017324c005cfb900171a84005c6c90017240c005c9010017178c005cf43001707bc005c1130017393c005cfdf00173a0c005c335001706dc005cf0d0017034c005c287001702b4005c01b00170de4005cf2500174154005c1b50017054c005c1210017064c005c39500173cfc005c49300170df4005c19b00173c24005cf9700173c84005cfaf00173cec005c3910017065c005c19500170704005cf9300173e3c005c00b02573eac095cfa702570edc095c38d02570dfc095c1b9025706c4095c12f025704b4095c12b069f41341a7d04b069f41241a7d063069f417c1a7d05b069f41e41a7d075069f41c41a7d091069f42341a7c15b03af07740ebc00903af430c075c3a701d70744075c467210d000e64e80039942000e6458003994e000e63a8003992a000e1a7800383ae000e076800381d6000e5d3800387ba000e107800397f2000e5f98003860e000e06f8003987e000e07a80038bc6000e0c58003866a000e60c800380060dee206837b99220dee1f4837b8d420dee14e837b822606265e38188869f11941a7cbab1921075e65381d783ae0d3e5d58c9083af322c0ebcc9503af0c8c0ebcc9d03af32840ebcca703af31d40ebc3dd03af083c0ebc1bb03af2fe40ebcbf303af0c1c0ebc0df03af0d5c0ebc34f03af075c1bdcc9106f7111c1bdc21f06f7321c1bdc10f06f7019c1bdc37106f705f41bdc0d906f7178c19a4371814a0dc6051837181420dc664f837187f60dc654c8371848e0dc611d837199260dc60c78370869f322c1a7cc95069f0c8c1a7cc91069f0fa41a7c0af069f039c1a7c6a1069f0a741a7c43b069f05f41a7c113069f0b7c1a7c0a5069f2f1c1a7c3fd069f324c1a7c387069f0bbc167416f82fa05be01f816f807605be1bd803880f7327403dc75d00f71d2c03dc75f00f7329c03dc16f00f7327c03dcb7900f70d3c03d442d848e10b62b7842d8a0632320b0cca702c32a1c0b0434f99420d3e645834f994e0d3e63a834f99220d3e5d5834f88ca0d3e1f080fa857f05f415fccf7058505e660584a681f7328407dc3c101f734dc1e1407b991a01ee653807b98ea01ee3ae807b994201ee0b7807b993e01ee5bc807b8e9601ee645807b992201ee5d5807b88ca01ee654807b843601ee600807b980601ee1ee807b953201ee07d807b993a01ee6ac807b863201ee64a807b8ebe01ee223807b990e01ee03d817985ba05e60c0817987c205e661e8179869e05e65fc86d681f7327407dcd5901f7111c07dcc8701f7019c07dcc9101f72eac07dcca901f71d7407dcca101f71d7c07dcc7501f724d407dc14501f70f8407dc50301f70d3c07dc2bf01f711dc07dc33d01f7044c07dc44b01f702bc07dc0fb043d01ee63a807b975601ee650807b991601ee232807b82f201ee0bd807b828201ee09c807b993a01ee033807b994201ee1f0807b878201ee281807b83d601ee15f807b80f610b20bccca102f3322c0bcc46502f332740bcc0e502f3330c0bcc179091b0c8c246c145091b0f84246c503091b01ec0f54477977a11de5248bf881f732a407dcbbb01f70fdc07dc0fb17f511ce63a8473845a11ce05f818082df32740b7c75d02df32840b7cc8d02df140c0b7c16f08e7111c6434457891a0fe2225c477089711cc225c14f0897000c08844499806044a223cc910d350fc665383f1888a0fc608b83f19802083a1f5cca707d731d41f5cca107d70fac1f8cca907e3178c1f7c3bb19410fae65083eb87d60fbe2f583ba87d7329c1f5cbab07d706ec1f5cbf907d711141f5cc3d04350ace63f82b282df05bc64e422b8a5a08aa1d6cf21075b3c8c1d6cf17075b07bc1a8409187de024606b83f0811f0244047c08f040d0e16650838587d60f0a1a3cc63088d02ae65080ab94b202ae3ae80aa8037321c00dc18d0037006c0a342e785ce124a0e2cf33038b1fec7984009a18a00260e28009875a00220d6c44b1941058e5bc8163993e058e5b5816396fa058e64681638516058e1a38163835a058e0b183859852) (ReplayFast.packedGroup 6 0x321c0c7c075031f11940c7c2bb031f03cc0c7c0e5031f32a40c7c5e3031f32340c7c34f031f11f40c7c479031f063c15fc221057f081c15fc541057f0a5415fc0db057f01441b842bb857e322a0c7cca1031f11c40c7c47f031f31d40c7ca63031f32440c7cbab031f322c0c7c465031f111c0c7cc87031f2ffc0c7cbf9031f0bbc0c7cc93031f0aec0c7cc9f031f2a640c742bb99160aee05182bb85760dee09c817c85df0aac646418f831e0bbe19982ef82260bbe1eb82ef93020dea072cca101cb32a4072c85501cb178c072cc7501cb298c072cc9101cb2eac072c34f01cb091c072cc8b01cb111c072cc8701cb01d4072c46501cb0bbc072cc9301cb063c072c0e5072b11fc1cac5cb072b15bc1cac223072b0f641cacc9f072b2a641cac333072b044c1cacbc7072b2ffc1cac3d706f725f41bdc2ad06f719241e340e59952039613680e5828a039664f80e59532039608980e5978e03962db8bf881b3329c06ccc7501b3324406cc74b01b31d7406cc75f01b3356406cc00301b3298c06cc07b01b3111c06ccc8701b301d406cc21b01b30c1c06ccca101b32eac06ccc8b01b3119406cc3dd01b3001406ccca901b324d406cc2ed01b3178c06cc37b01b3043c06ccc0b01b3325406cc0f301b3039406cc0d9072b0c9c1cac30106fb07fc1bec22106fb16845fc40f3991603ce079837d88a60df6161837d81420fea079cc8b01e70b7c079ccf701e703cc12d437b99420dee648837b97560dee645837b88ca0dee0ba837b91e20dee64a837b86f60df63c4819a86f7298c1bdc2c506f72ffc1bdcbf306f722741bdcc9306f70aac646436f858a2ffa0bacc9102eb298c0bac3e902eb1e240bac21f02eb1a340bac6a102eb0b140bac4ab022501d66488075975601d66548075994201d6645807598ea01d65b9807596c201d65bc8075993e01d62f1807588c201d6136807587b201d6051807588e201d623a807580ea05d6208817582fa05d667b8175992a05d6253817582ea06ea1a7c357069f0dbc5f9408381060d3e27b845c861314d4184c52104dd0a4630f82918c560a42075d08d01d70774075c0eb051d0bde65482f788fa0bde17b81fe8243322c090ccab0243036c09042039942080e2f182038ade080e0af82038a82080e29f8308813b0274101cca104070d54101c0fb0407057c101c47104050d1e18381a28327324c0c9c33307d9054e0be80ef990e03be0c180ef805e03be01880ef80ba03be0118caa800b000c002c74b000b3564002c75f000b1d74002c00501df064c077cca101df322c077cca701df31d4077cc9101df2eac077c15301df037c077cc0d01df0f74077cc9501df2de4077cc9f01df11840774153994e054e64881539756054e1f4815398ea054e0a98347865e0d1e64f834784e20d1e0778347992a0d1e43883468327000c0c9cd59032700140c9cc8d032701ec0c9cca90327298c0c9c75d032732840c9c74b03271d7c0c9cca7032731d40c9c34f0327054c0c9cc9f03270dec0c9cc9503270df40c9cb6b03272df40c9cb610327178c0c9c43d0327120c0c9c19301850df6653837d98ea0df610d8c9086f732841bdcc8b06f71184077c44701df03bc643434f8eba0d3e650834f8e960d3e645834f8ebe0d3e653834f981a0d3e64a834f869e0dee5bc837b993e0dee230837b81de0dee2238c86869f329c1a7c0df069f31d41a7c3dd069f2eac64840059ab20016002834f994e0d3e63a834f86f60d3e1a7837d994e0df663a837d843632421bdcca706f7037c1bdc34f06f70f741bdcbab19210d3e40b834f83021262002c005069f01ec1a7cca9069f000c1a7ca63069f1d741a7cca1069f1d2c1a7cc8b069f35641a7c75f069f329c1a7cc75069f32441a7cbab069f1e741a7c789069f321c1a7c347069f037c1a7cc0d069f30241a7c3dd069f32541a7c21f069f2de41a7c1bb069f327c1a7c5e3069f0eec1a7c41d069f10a41a7c461069f028c1a7c411069f0c8c0be4347994e0d1e5d5834794c60d1e645834798ea0d1e107834782a60d1e2228347993e0d1e0dd83478b6e0faa15dcca10577177c15dc20307dd0a3e251828f857609fe861800882a7054c653407b994e01ee03d827f975632420c9c28f0301054e5bc8153950e0c6a095c521018501ee03d812b992a04ae001812b8eba04ae650812b8e9604ae645812b9ab204ae3af812b994e04ae63a812b8256054e107815388ca054e1ee815381be054e600815382a6064e0c9827f858a066e645819b888e066e1f4819b990e066e05c819b81ce066e15f8195814a065605083fc8327298c0c9cc7503272ffc0c9cbbd025b04b4648415394c6054e653815398ea054e0a9819397fe064e5dd8193843e32420a9cb2702a7087c648412b80f604ae3ae812b8e9604ae3af812b994e04ae650812b96f204ae64f812b991604ae230812b992a04ae077812b888e321a077cc8b01df039c077c0a3057d01ee001807b94c601ee6ac807b994e01ee63a807b980a01ee03d80ef841e03be5b980ef96c203be08f80ef81de129a061c5eb0185047e5b0811f888a047e162842480f7329c03dcbab1921002e09d811e8007329c001cc9d000701ec001c12b00073274001c75d00073284001c00b0007000c0a9cca902a701ec0a9c43302a735640a9cca702a7054c0c9cbab1921)) (q (ReplayFast.packedGroup 6 0x266468009837a002679080099e7600261b980099f1e00267d38009871e00260dc8009873a00268258009a0be002683a8009a12200261d48009801206de86181b7874e06de84681b7a0e206de82d81b7a09206de1cd81b7836206461bf8191871606467db8191832206de0f781b786a20db200fc021003f06dc00fc339003f325400fc01f076707147a6433980420ce60db8339803e0ce61128f4a804302a4010c0211e310b561d98c908337066c16acc9d05ab0ce416ac2d5193d06de7a181b6861f0c3c64b444580d208ea221c30b0887060c220c3c908830f6c655436f94c60dba054c0a9087f3b1c21fc1a91d890d36521811285ab0d3416ac2d5190d10de639843798ea10de6508437834e0cc2075d07501d7416c075d09101d741c4075c15b01d510d61588c8c8867033c089442d8b16068a215c18d085700740a3442785c2109e0d3842788c208fa212d10f084b091c888441d834e107623082ba88371bfc64a419786ea065e0cb841b9e96106e1128f3a88274194209d079082741ec209d06b082711a482f41418282104e1938413822210462c681fe84d73284135ca5904d509fe606827f9806110a0e8d08b03a3421c0e8c1dd03a3074413f43fb82960fee05983fa881b42f4206c1a12175101611e83dc87eb0a4464e42bf99420afe63983e283a7074c15fc2bf191d04261ee810982120cba1f7cca707df0cbc1f7cd7d041d0fae21f8ca6879b325c1e6cc630805088e653822398f60f72055c0610157088c055c8d30155095612a8ca687970b841e5c20f0797058c64743c5992a0f167ef83c5838a1102141c2e905070a0c64943bb882611b21cac481072b29745f9427796ee09da018c039006332fc01842b387c20aca195c1a90657063c19542f191aa0bc61be82f185e210da18acbbf062b31a45fc431384e20c4e2308313993e09461288ca685e30c54178c1a905e32354178cc6905e3100c178c37d05e33254178c92b05e30bc4649422d862608b60c7822d845a06021bec1a906fb0c54200437b98f60dee548831a84471884111c62b0447321c111c0671939068611181a086e329741b8c23306e317c46504363994e0d8e5b5820e856b101415aca611941091615a8c8e802b32a400ac245002b36241fa400f801e005600a8caa858f31ec0fc427384e6325209dc3230277044409dcc95027704ec139cc0504e7245413942578336095a126c271049900860108f28815302a424842bf8f423242138c271194d06a63af81a98352325a0f0c08b03c1089e1138c8e8083010c02042b390aa10b2153c2b3192d0926632842a847708ec6464205853a07d2085c2490217093c085c35b0ae90246649809192220242065c2050197032c085429399260a4e1e882939a320f2a048c86901210a462f58450849727b4125c2c715dd091e557824a83370ce40cdc363193d063e123818f8526325a0c5cc9703171d740c4cc9703132444200412f86ae04be59b8184825b0884096c307025b30f407d4107992e041e3ae810791ce07e207dcca901f70bb40ff40df992e037e46380df923a100206cc24701b30a2c0fc40c5995203160ff80c59a860f32057c56d015f350c2b9407b843601ee06f83dc80eb329c03acb7900eb2a1c1ee403b844600ee56a80fa800b0f6422e4003994e000e63a80038e96000e3ae80038ebe000e6ac800380060016531800580f60016002803b992200ee223803b975600ee643803b80ea00ee10d803b87ba00ee06c803b81ce00ee3a5803b8eba00ee3a1803b8ebe00ee6ac803b857e00ee63a803b994200ee648803b975600ee645803b94c600ee223803b990e00ee03a803b88ca00ee654803b807602be64a80af815e031615d80c58146031664f80c5937a03164dd80c5825a03165ff80c5818a041a096cc91025b2eac096cb27025b0b14096c21f0335041e5f9810788320f12062cc91018b034c062c107025d00ee63a803b9ab200ee648803b975600ee0ba803b8eba00ee650803b8e9600ee645803b88ca00ee223803b990e00ee531803b8ebe00ee438803b91fe00ee439803b858a00ee5ff803b97e600ee2ef803b818a00ee646803b825a00ee0ca803b978600ee069803b8daa00ee0be803b894e00ee003803b84ee00ee4ae803b993e00ee1f7803b886600ee114803b844600ee04e803b8076062601f80e5997a00da062cca1018b177c062ca63018b322c062c7a1018b087c062cbc3018b041c062c113018b0314072ca9901cb327c072c0a301cb0fbc072c17d01cb10cc072c3c501cb0f54072c22301cb0a44072c03f013902be63a80af992202be5d580af857e02be0ba80af860e02be65080af991602be53180af888e02be64380af80ea02be23280af992a02be0c580af983202be20680af81ca02be0a280af831e02be05c80af858a02be5ff80af97e602be0578189843e06264088189978a06260c08189854e324a057cc91015f3254057c29d015f04b4057c0af031105166508145995205162f1814481cb3244072c0e508e50afe18382bf98ea0afe65082bf99220afe5d582bf99160afe53182bf888e0afe64382bf80ea0afe23282bf99520afe08782bf98160afe08682bf992a0afe07382bf81e60afe2f182bf81ca0afe0c7814586fa05120c7cc75031f32840c7cc91031f2eac0c7cc8b031f298c0c7c447031f) (q (ReplayFast.packedGroup 6 0xba4063cc95018f324c063c869018f031c064c1a901931b5c064c6c901930b0c064c17f01930d7c064c27101930f8c064c0cf0193044c064c6ff0193038c14f40c785ca031e64a80c785d2031e64980c790d2031e17680c79942031e4fa80c79aaa031e35080c78d1a031e06480c7818e03a652180e98d760b9a064c2e90193324c064c38b01930f94064c0c901d303a414f438f99260e3e650838f93ea0e3e653838f96d20e3e548838f82c20e3e089838f86660e3e521838f86be0e3e06783e286db0db464b437b979e0d7a173c42106bd009601282e7994e0b9e18382e796d20b9e638821a85ab0b541e24257887e0b9a0cdc2d50337103412b4119887e04660cd8119881a04620aec43f02b90de60cd8396803f007c1bcc2d506f10d8e16a8f8e86a7066c824402180423d0a054c0a91e1d0cfe0108f4485ff0b547c942fd85aa3e5a16dc19b20950afe0cd904c848f02a47864245834e091664b824590aa06aa025cca1009727d4025c0e700970ce4025c04b048b09c4122c1a9058508d61228c96843b329c10ec307043b2da418d4025804a08766388ca6842f32a410bc45f042f0ecc1aa40779d0601de0a1841a804b009403bcc9700ef355403bc6a100ef1a3403bc077042f069c10bc217043b0cc410ecd071919085e19f8ca680ef01dc10bc68d042f1a8410bcd55042f328410bca5d042f328410bc9f5042f329c10bca91042f0afc10bcca7042f2da410bcbab042f0d4c10bc1f703ff038c2194077804a01de64b80779a3601da0bdcc8702f700fc17f40b784ba02de0ec820a80ef328403bc9f500ef1a8403bc68d00ef329c03bcb6900ef2a4403bc33900ef0c6c03bc38b00ef06a403bc6d700ef0cc403bc3e300ef091c03bc55707a10096012807780ee02de63f80b78d3602de64380b79aaa02de35080b78d1a02de65380b796d202de5d580b780f602de23280b7836602de08980b7993a02de52480b7890a02de0b880b7992602de1ab80b7991a02de15180b780ce02de05b817b847e05ee647814180060a9a05bcc8d016f31fc05bc1a9016f0cac05bc2a7016f08ec05bc1cf191d01de63f80778d4201de346836c804b009403bcc79194d01ce028841480973284025c9f500970e3c0254025804a01ce1588c8c804b1a34012c6a1004b0db4012cca7004b2da4012c37b004b1a6c012cc87004b3554012c695004b039c012c3a9004b0094039c0a500e708d4039c2cd00e7323c039c79f00e7220c039c88900e73234039c07500e72154039c36300e71194039c2ab00e7044c039c18100e707ec039c25b00e705ec039cc9300e7043c039c8f700e7087c039cc9500e72f44039c14100e7064c039c42900e703fc039c0b700e70bf45d24025994e00965b480258d1a0096350802586da00961d4802586f6009634d80259aaa009634a802581ce00960128073835201ce1618073975608c2012cca9004b321c012c1f9004b063c012c855004b0b6c012cc8d004b323c012c2ab004b073c012cc93004b099c012c189004b3254012c21d004b085c012c3b7004b0b0c012c177004b0694012c199004b0504012c429004b0094039c12500e7021c039c20b00e7162c0d140258b3a009603b8025840e00960ff802580e600921dbcbab04610ea66aa83a9876e0ea60d483a987520efe11a83bf991e0efe64683bf90aa0efe15583bf892e06021d4c69507531a841d4c68d0753039c1d4c2c3075305fc1d4c369075308c41d4c4590753117c1d4c88707510db6653836d99420db64fa836d8eba0db61b683bf95220e2a1bdcca706f717ac1bd43b781be0ede1f98c8c86f732841bdca9106f50e3e063838f94860ec21b2cc6d06cb2eac1b2c47706cb044c1b2ca8706cb300c1c7433f867e0d962f783658bd20d96543836586ca32a20a0cca9028304e40a043b3864e10421d4cc030753113409d438f96d230e21c5c3e5071703241c5c0e3022509163ae82459aaa091611a824486f732141bdc9f506f729741df436d994e0db65b4837a86cb2eac1b2c47702250cfe2f7833f8bd20cfe653833f99520cfe5b4833f894a0cfe5d5833f86a60cee23b84488673041419cc04b06731b5c1f1404b86723282024c0490097012c0fa433998d6118a194c1d3065335541f44309990e0c2619f830983aa00ba00acca9002b249400acbcf00290a361ec828d8bc60c22112c4611941074620681d083af08940ebc423191d074684681d6836f06dc0e8c355066906de23a833a83230ca40c8c365192500260548009803e0026010800985aa00260cd8009881a00267a1800986ee00267cb80099f5e00261468009873200261cb80099e32002678780099e4a002679f800986ea00267c980099f5600261c98009838200261cf8009a09a00261dc8009837a002679080099e7600261b980099f1e00267d38009871e00260dc8009873a00268258009a0ca002683c8009991a00260c88009836200261cd8009a09200268308009a0ea0026848800982b6002600481b7a0b606de23381b7a0e207420c8c2d50321002605480098042002600f8009881a00260cd800985aa00261bc80099e8600261bb80099f2e00267d78009873200261cb8009876e002678c80099e1e002679280099e7e00261ba80099f2600267d58009872600260e08009873e00268268009a0c6002683c80098756) (ReplayFast.packedGroup 6 0x2de65480b78eba02de18780b7820a02de0fc80b784d602de06580b7876202de64a80b787ca02de0c780b7863602de15a80b7834202de11e80b796f202de0f580b78ae602de13280b7991e02de04680b7814202da066c1d904b9032e65080cb9806032e1a683b0818f324c063cc03018d0096653802598e20092025cca700973034025ca8702390096012804b8096032e17080cb991e032e16e80cb992a032e65380cb96d2032e6aa80cb8d42032e34680cb82c2032e08980cb8196033610d80cd9756033652480cd82e203360dd80cd965a05e2065c04b01970ac464640c99926032619980c997a20d7a025cca700972da4025c04b01930094064c69b0193321c064cd5501931a84064c68d0193325c064cc7901930324065c1a901970914065c32b0197323c065cc8d01970b7c065c1cf01973254065c16101970624065c1130197324c065c2ab02f5032665380c9992e032663c80c99aaa032606480cb90aa032e00181f88193329c064cc97019331e4064c0cd01933254064c0c90197012c065c69b0197321c065cd5501971a54065c0e70197323c065c0a10197032c071c1f901c70604071c75d01c73234071c1cf01c72eac071cca701c7325c071cc7901c72da4071c46501c705f4071c0f701c706cc071cc9d01c7178c07140f7922203de1558c9281d311fc1eb40cb994e032e5d580cb992e032e07380cb8d36032e34680cb9aaa032e34a80cb8096032e06480cb819a032e64a80cb8d42032e65380cb96d2032e63c80cb82c2032e08980cb990e032e64780cb8142032e64680cb839e032e07b80cb82fa032e0b680cb926a032e3ae80cb8d92032e36a80cb87d6032e07480cb9926032e04880cb90d2032e24280cb8486032e1af80cb8bbe032e05880cb97a2032e07180cb822e032e64e80cb93de032a074c69b01d31a34074cd5501d30334074cc9501d31a84074cca701d32da4074cc9701d331e4074c16101d3044c074cc8701d3323c074cc8d01d3073c074c18f01d305b4074c6d701d307b4074c17101d306cc074c35701d303a464e41ed855632320b6cc9702db32340b6c18f02db329c0b6cc7902db06240b6cc9302db05b40bdcbab02f729240bdc20117e505b6653816d992e05b663c816d831205b6646816d8556324a092c3ef024b23c41f440f7994e03de64b80f798f203de02580f7975608c2066c025019b329c066cc97019b0b7c066cd55019b31e4066cc8f019b2154066c00303f1032665380c9992e032663c80c99aaa032665480c9819a032664a80c98806032648a80c98dae032636a80c981920602066c68d019b1a84066cd55019b325c066cca7019b0d94066c0cd01ef31e407bcb6901ef012c07bc02501ef1a6c07bcc8701ef1a5407bc0e701ef0b7c07bcc8f01ef215407bc1f901ef060407bc6d701ef1b2407bc75d01ef1d6407bc74301ef03dc092c2bb024b0294092c2cd024b0fec092c889024b1e7c092c2bd024b0fc4092c1ed024b105c64e40f7923a03de64980f7922a03de49080f7804a03de16f80f7991e03de42a80f799ee03de65380f798f203de5b480f7809603de35080f78d1a03de13880f7846203de1b480f7843a03de44480f7976a03de60180f7987a03de62180f7852e03de1ff80f7822603de1eb80f78c9203de09380f786aa03de14d80f7859e03de1c380f792ea03de4bb8cac819b329c066cc97019b31e4066cb69019b0094066c69b019b321c066cd55019b1a84066c68d019b0be4066c22d019b1004066c181019b1b5c066c855019b323c066cc8d019b0b7c066c1cf019b3254066c161019b044c066c0cd01ef05c407bcbab01ef0d5c07bcb3701ef121407bcc9d01ef324c074c0670475033664b80cd9aaa033601280cd994e033663c80cd85f203360c080cd90aa033664780cd8802033635080cd8d1a03365b480cd85be033664a80cd82c2033608980cd8d92033606680e9992603a643480e9978e0d7a071cc8701c7019c071c17b01c704c4071c02f01c70cf419340cd85563232065c0f5019703e406540c98d42032634680c9804a032665380c996d2032663c80c990aa032664780c985be032664a80c982c2032608980c9824e032634d80c9990e032605080c9809603266aa80c98d2a032607380c9995203261b280c982da032660280c984e2032610780c982fa032612a80c9910e032613980c985ae032600580c9824a032619e80c98696032664e80c993de032606580c9877a03265c880c9819a032606983f680973284025cca700972da4025ca9100fd0096653802598e200960258025804a032606480e39952038e17280e3992a038e65380e396d2038e6aa80e38d42038e34680e382c20a0a064cca701932da4064c0c901c70c6464a40c98096032665380c9817e0092063c113018f0ccc1bd404b804a012e64b804b85f2012e02580c79aaa031e65380c798f2031e1be80c78302031e42a80c7991e031e11f80c7975608c2025cca1009731f4025cca100970094025cd5500971a84025c68d0097012c063c235018f03dc063c0c701930b94064c2e901933254064cc93019321a41c740c79942031e4fa80c78d42031e34680c79952031e19c80c79522329a025cca1009727d4025c02500973554025c69500971a84025c68d0097039c025c04b018f32a4063c2ed018f0db4063c2e5018f))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6042813d991e04f6189813d80ea04f65bc813d826604f6051813d814a04f6089813d824e04f6129813d883204f621d813d993a04f6214813d811e04f6188813d870a04f6180813d992604f623f813d866604f609e817b923605ee001817b978e05ee0fc817b97fe05ee1eb817b855a05ee598817b964e05ee4be817b844e05ee1e3817b821a087a09ecc97027b000c2004133991a04ce27f8133990e04ce0bb8133858604ce09e8133826605ee0d4817b833e05ee0d2817b863e05ee17c817b811e05ee649817b866605ee034817b827205ee29f817b8a8205ee14a817b9956006620a8019803200e209cc56f027312741e8408f85563232042cc95010b03dc042cca7010b0fbc042c307010b1a34042c6a1010b3554042c0b7010b325c042c16d010b1a6c042cc87010b1a54042c0e7010b0284042c177010b04e4042c085011f08b4047c32b011f085c11f4085810a023e27f8c8c810b039c042c695010b02dc042c69b010b321c042c0a1010b05dc042cc95010b03dc042cca7010b0fbc042c307010b031c042c68d010b1a84042cd55010b0094042cc97010b05b4042c161010b0f74042c465010b2a1c042c23f010b044c042c1a9010b067c042c1ab010b0c7c042c127010b0be4042c323010b0214047c819011f3234047c08f02f701a40bdc6bb02f70aac649408f990e023e646808f839e023e64a808f805e023e20a808f8692023e047817b87d205ee105820480d3019c034c06902f732740bdc3110dc10216042817b8a560332042c17b010b021421640f787de03de06380f78d1a03de35080f79aaa03de05b80f7992e03de0b680f7994e03de34d80f7990e03de34a80f781ce03de62380f7988a03de61f80f7980203de60180f7863e03de20080f7830203de08980f78dae03de36480f78eba03de3a180f7824e03de1eb80f786ba03de64780f796f203de12880f7862603de22a80f7858603de20c80f7887603de05180f7993a03de21480f792d603de15680f7870a03de10f80f7844e03de1fe809f92ae027e04f83c6818f325c063cca7018f3554063c6a1018f1a34063cca9018f318c063c0f7018f329c063cbab018d05de0bb817e82f7082c0bdc1ed02f7073412f417799fa05da063cc97018f329c063cca9018f318c063c0b7018f3554063c6a1018f1a34063c0e7018f0fbc063cc01018f3014063cc03018f3254063c113018f049c063c0c702f7063c0bdc32b02f707e40bdc18102f71b5c0bdc6c902f71d740bdcc3d02f7310c0bdc3d702f70d740bdcc8f02f72de40bdc25102f70c4c0bdc24d02f710640bdc21f02f725ac64e40c79952031e65380c7992e031e63180c787de031e35080c78d1a031e6aa80c7804a031e05b80c782da031e34d80c7990e031e0bd80c783b2031e23280c783d6031e10080c78d42031e34680c79806031e08980c7824e031e60280c7992a031e18380c7992e031e63180c78d36031e64380c79aaa031e34a80c781ce031e64980c7923a031e06f80c7979e031e19980c7863e031e0c080c7818e087636b821d8e86087615d821d847e087621d821d88320876441821d853a0876647821d8852087664e821d832a08760fa821d860208763ff821d829e087615683d684030aac64641ed841607b608a81ed8a4609820f5cca903d7329c0f5cc9703d7318c0f5cd5503d70be40f5c31f03d710040f5c23f03d7000c64741d9847a07665bc81d9991e076605081d984ba07660e78c8c82f7329c0bdcc6302f70fbc0bdcc0302f72a440bdc75d02f704140bdc22302f7092c0bdc23d07e905b6653816d8bd605b62f1816d995205b663a80f79756032e23b80cb88920fba05bcca7016f328405bcc73016f1a3405bc6a1016f355405bc69b016f321c05bc025016f02dc065cca701973284065ca910197032c07bcbab01ef297407bc07f01ef0fbc07bc17101ef2fe407bc35701ef07fc07bc3df01ef0f8c07bc75d01ef068407bc0f7192d032e065816d992e10d207bc2e30309032e06580f7863a03de01280f7994e03de65080f78eba03de34680f78d4203de6aa80f78d3603de64380f7816e03de54880f783f203de0c780f780fe03de65080f78eba03de13580f7993a03de27e80f7952203de11e80f794ba0ae2065c0250197329c065cca101971d74065c26b01973274065c4fd01971a34065c6a101973554065c69b0197321c065c0b7019705b4065c0cb01ef32a407bc0f702f7329c0bdca9100fd03de17181608197329c065cca101972a44065c0cb01ef03dc0bdc2e3063505b6012816d994e05b6650816d8eba05b6135816d993a05b627e816d8d1a05b6350816d9aaa05b634d816d990e05b605b816d952205b60fc816d831e05b607b816d995205b60b0807e806300c46434161847a05865bc81618aea0586647816186b60586050825c81ef329c07bcca101ef2a4407bc10501ef032c07bc3e501ef0c6c071c1a1030902de65080b7994e02de63980b7994e02de65080b7952202de07180b78bda02de2ee80b7816e03de64b80f7995203de3ae80f7861e03de06580f7992a03de18d80f785be03de5bc8c8e81c7329c071cca101c72a44071cbab01c72974071c3ef01c72fe4071c1ff01c70f7c071c75d01c7325c071c5e501c70cec65440b7994e02de65080b7952202de2f680b78bba02de69f80b7992e) (ReplayFast.packedGroup 6 0x3e350800f8d1a003e008800f991e003e16f800f992a003e058800f8096003e089800f804a003e05b800f8bd6003e34d800f990e003e64b800f817e003e654800f8216003e009800f994e003e6aa800f81ce003e1ee800f88ca003e1f5800f9522003e0078091993a02461888091883e024664980918122031e12180c79222031e43480c78312031e19980c781f2031e07a80c78daa031e1af80c781a60f52007cc87001f0284007c5eb001f08dc007c291001f105c007c031001f1504007c52b001f0694007c199001f003c13a40b1992e02c600880b1991e02c616f80b1992a02c665380b196be02c65b880b19aaa02c635080b18d1a02c663a80b187de02c660680b1822602c620f80919926024604880b1848602c643480b18162031e0648116817f329c05fcc63017f30141f74011816e004665380119aaa004635080118d1a004600880bf834e02fe2f880bf818e02fe5d580bf85ea02fe06580bf995202fe07b80bf96f202fe07980bf866202fe14180bf817e03f60258c9481ef1a3407bc6a101ef355407bc0c701ef329c07bcbab01ef032c07bcca901ef1a6c07bc0b701ef004407bc2f501ef17c407bc1a701ef321c07bcc8f01ef08fc07bc27101ef03dc07ec46501fb047407ec43701fb09fc14140f7991e03de05080f7847a03de0b58c8c8197329c065cc5d019503ce34680f38d4203ce6aa80f3818e03ce65380f3975603ce5bc80f3816e03ce00880f3834e03ce63a80f388ca03ce03a80f386e203ce08980f397f203ce64680f3978e0baa063c435002302dc008cca700231a6c008cc8700233554008c6a100231a34008cc97002305b4008c0c700230044079cc7501e72eac079c3ef01e70c1c079c0f701e703cc07ec35701fb05c407ec17301fb1b5c07eca6301fb292407ec22101fb30fc07ec40101fb327407ec11301fb0be407ec4f501fb01ec07ec07501fb068c07ec23d064903de65380f7992e03de63a80f79aaa03de0c780f783f203de00180f7991e03de1408c8c81e7329c079c01101e72eac079cc9701e731d4079c3ef01e70c1c079c0c701e71a34079c6a101e73554079c02501e702dc079c16d01e71a6c079cc8701e7004c079c16101e701ec079c46501e7044c079c47701e72924079cbf901e70884079cbc701e7035c079cc9301e70bdc079c0f301ef06a407bc19f01ef0bc407bc13901ef1b8407bcc8d01ef0a5422240f3994e03ce63a80f38d3603ce64380f39aaa03ce34a80f381ce03ce11f80f3858603ce64780f3800603ce64680f3880e03ce10380f38a8203ce14a80f381b603ce028823a8023329c008cbab0021005e01c801780ba005a008cc970023329c008cc750021032664980c99222032204dc0ad012f0574004408f9c9a023e35f8e4e8113078420a4041826a0102042c1a3010b162c08a4033864a0a62006c00d006500660288018807713fc64640138a7e004e1e7856e8023031c008c68d00231a84008cd55002302dc008cc97002305b4008cca700231a54008c69b0023039c008c3ef00230c1c008c03b00233014008c0110027063c009c22d00270cac009c1f900270604009c75d002711ec009c8f700272444009c20700270314009c553002711f4009c09d0027004c042cc8f010b2de4042c251010b115412d40138a82004e29f8013990e004e05080138512004e1ad801382ee004e01f8013826e004e01e8013802600e2008c03b00233554008cc9700230044042cc8f010b016c042cc93010b000c0c4405b85563232008c03b00233554008c0b70023004402dc31300b708fc02dc1ab00b70c7c02dc8190249004607380118d2a004605b80118d3600466438011814200460bb801187de00466538011807600466028011860e004606380118d1a004635080119aaa00460128011992e00460b68011810a004611f8011835200460d280118332004618f80118312004617c801188f6004610380118a7e00462a080118a7600461ad801184ba004613380118a560046014801184ea004604d8011812e0046655801180b600461508011802200e2042c0a1010b1194042c23d010b0584042c089010b076c042c551010b1254042c243052500ee1f7803b818e00ee346803b8d4200ee6aa803b816e00ee64b803b82da00ee653803b8d3600ee643803b8d2a00ee073803b992a00ee042803b991e00ee5bc803b84a600ee128803b862600ee03a803b822600ee646803b824e00ee047803b831e00ee195803b81b200ee126803b81e600ee20c803b887600ee36b803b8daa00ee364803b8f3e00ee3c4803b821e00ee64e803b885200ee08b803b807603de18080f792d603de11480f788fe03de07e83d6811f0094047cca7011f02dc047cc97011f0214047cc8f011f0c4c047cc8d011f13fc047c6a1011f1a34047c075011f044c047cc95011f03dc047c3ef011f0c1c047c0c7011f3554047c16d011f1a6c047cc87011f1a54047c0e7011f04cc047c13d011f06a4047c19f011f0664047c31f011f055c047c08f02f70be40bdcc9302f704e40bdc33302f70bcc0bdc53f02f715040bdc29502f701a40bdc0db02f710540bdc1f302f72f1c0c9413d8d3604f6643813d81ce04f6346813d8d4204f634a813d9aaa04f6012813d816e04f664b813d82da04f6063813d994e04f61f7813d860e04f664a813d81ee)) (q (ReplayFast.packedGroup 6 0x422c002c147000b0634002c1dd000b0074002c28f000b0e9c002c005212d00c6643803180b600c67ef8031992a00c60658031995200c68cf8031a31e00c60ef803186b200c60e38031894600c66538031992e00c663a803187de00c66068031822600c60478031949200c65fc8031978e00c6067803181a600c66498031a0aa00c66468031806201860c78061850201860078c8e8063329c018cc97006331d4018c17100630d5c018c06100634484018ca9100631d74018c03100e7038c5774061991a01866538061992e018663a806182e201861ab8061837601861f58061a02e018664380619f3e01860398061991e01867a680618216018611d806180ce01860308075993a01d683580759cce01d61628075887a01d61438075816601d605a8075836a01d67998075828e01d612b8075829a025a039cca700e7325c039cc7500e70fac039c00300e7087c039c1250801016e065805b9952016e653805b85ba016e16f805b992e016e647805b98ea016e001805b8422016e007805b80ea016e200805b831e016e089805b85f2016e646805b9492016e5fc805b869e016e110805b81ae016e5e3805b840e016e649805b852a016e11d803b80c201a2000c00100770ac4646400b9d06002e0058e808003000401dc03b00b7323c02dc281191900ee000803b831e00ee6aa800f992e003e653800f98ea003e00181f88003003c000c0010077355401dcc970077329c01dcc750077000c01dc18900770bbc6494031994e00c654882228003325c000cca7000331d400040198bd600661ec846e801b103c006c1b5001b095c006c08f001b128404d4007991a001e00c8c8680033254000c01100030b7c000cd5500030094000cc970003003c000c03b0003329c000cb79000302dc000c5eb00031a6c000cc8700031a84000c68d0003039c000c3ef0003094c000c313000301d4000c3070003044c000c03100033274000cc8d00030004003c0a5000f0254003c08b000f028c003c167000f024c003c0b1000f0214003c007001b016c006cc93001b027c006c073001b0034043c0bf010f043c043c117010f2f441b7400d990e00360d0800d890e0036101800d813a0036043800d80a20032039c69b00e7321c039c5eb00e7016c039cc9300e71a84039c68d00e7044c039cd5500e700ec039c0730173068405cc0bf0173043c05cc0b9022d02fe35080bf866602fe34680bf822602fe18880bf994e02fe18380bf992e02fe6aa80bf87fa02fe44180bf82ea02fe00180bf978e02fe08680bf880202fe5ff80bf878e02fe17c80bf92fa02fe074814481732f441b74073991a01ce2b78073840601ce13a807383ca01ca04fc79f04ed001e34d8007990e001e0518007814a001e03a80078d1a001e18880078d42001e089800787de001e653800796f2001e6aa80079802001e6228007987e001e62380078302001e20080078d92001e1eb800792d6001e1f88007843e001e4ab8007800e027e0ca809f9302027a042c0b7010b02c4042cd55010b1a6c042cc87010b003c042cca7010b2de4042c011010b3254042c001010b024c042c6a1010b1a34042c075010b044c042c025010b325c042c03b010b0c4c042c0a3010b0294042cc8d010b039c042c253010b0fbc042c307010b00c4042cc9d010b0c44042c2df010b33dc042c5eb010b074c042c329010b0a54042c1cb010b0754042c195010b052c042c29d010b15bc042c1a1010b027c042c08501730b3c05cc2f90173000c20040858582021611c8084813f0fbc04fcca7013f2de404fcc97013f311404fcc3f013f311c04fc401013f1b2404fc743013f0f5c04fc96b013f0ab404fc09f07e102c66aa80b18d3602c664380b1801e02c665380b196f202c600880b1800202c604980b1816e02c664b80b1862602c635080b18d1a02c603a80b1822602c601280b181ce02c612980b187de02c618380b1806202c664e80b1995202c660080b1816202e61f880b997960dba058c69b0163003c058c0250163325c058cca7016302dc058c31301630044058c0e70163094c058c3ef01630c1c058c03101633274058c79f04ed024e3c48093832a024e05c83e880031a84000c68d0003003c000c0750003044c000c0e700031a6c000c0250003329c000c0b700030044000cc9700033554000c03b0003094c000c31300030fbc000c307000300c4000cc9d00033254000c69500033234000c31100030944000c5eb0003321c000c2bb000306a4000c19f00030694000c199000307ec000c31f0003214c000c84500030be4000c0930003311c000c013000304e4000c535000314ec000c54300031504000c295000302c4000c0570003021c000c183000300bc000ccab000318ac000c0690003046c000c6b500030344000c0d500031ae4000ccad0003279c000c001017f26f41de4057991a015e6438057883e015e08a80579926015e199805780d2015e02b8038816317ac058cc9701630e24058c49d0163168c07d4093991a024e654809381be024e1558c92806317ac018cc87006308dc018c2910063105c018c0930063059c018c31f00630be4018cc8d0063019c018c30900630aac018cc9300632474018cca900630214018c295006300c402bc0570829003e00780b189fe3232048cc9501232444081400f992e003e653800f98ea) (q (ReplayFast.packedGroup 6 0xee488803b81be00ee199803b995200ee01d8048803b16bc00ec01d00970ac4646401d991a00766aa801d80960076028801d991e007664b801d98e200765d5801d8d360076643801d8002007664f801d81460076346801d81ce00760e7801d8776007664e801d966e0076531801d97fe007600e80579942015e3ae840a803b012c00ecd55003b014400ecc8f003b0b7c00ecc95003b015c00ec01d00cb0aac64940578002015e025805798e2015e07380578d36015e6aa805780a2015e647805785be015e64a8057992e015e34a80578d42015e346805780ae01960c08065922201961558c9280af31c402bcc8700af327c02bc0a300af014402bcc8f00af073c02bc3bb00af327402bca6300af325402bcc9700af015c032c1a900cb0624032c2ab1925015e0c78057993e015e63880579756015e64380578146015e6478057839e015e1dd8057993a015e59b805797fe015e1108057992a015e02b806584c601960328071863201c62278071922a01c66028071849201c65de807196ca01c621c845680cb321c032cc9f00cb028c032c46100cb063c032cc8f00cb073c032c26300cb001c032cc7100cb01c4032c3db00cb0f24032c07700cb0864032c21500cb0194039c40900e7081c039c08700e70c1c039c5a900e7324c039c21b00e707a4039cb65012101c62db83c280af08f402bc07b00af044c02bcbc700af0aac64940518282325a025c04b00a317ac028c5ed00a31774028cca100a3325c028cca900a331cc028c75d00a3037c028cc93083d012e025805185623232025cc8d009713fc025cc97009731d4025cbab00971a6c025cc8700970004025cc9f0097028c025cd5500971a54025c6a100971a34025c0e700970064025cca10097041c025c18f00970104025ca850097012c028cc8f00a30b7c028cc9500e9012e650804b820e012e643804b993e012e051804b809600be64b802f994200be083802f831e00be3ae802f89fe00be643802f834200be1e9802f80e200be694802f993a00be082802f8aea00be055802f995200be29a802f852a00be29d802f805e014615b8051868a015a025cc9700973284025c75d0097063c025c4ff0097327c025cc8700970e24025c46f009715bc025c41f00971484025cc930097037c025cca900970a54025c53b00970adc02b4041880a01ca00cc4ff0033325c00ccc870033327c00cc0a30033118400cc02500330f6400ccc8f0033003c00cc0030033063c00cc4010033061400cc41f003304ac00cc019008315bc020c07b0083324c020c9110083037c020cc95008332a4020c2bb0083004c020c295008314ec020c19f00830664025403982fa00e60208039994200e6643803982be00e604e803988f200e601f8039824200e6028803881170d0464f40899c9a02260808e4e8023004464b40878556323203bcc8f00ef321c03bc1cf00ef028c03bc17d00ef010403bc077010f054c043c3a504c5021664680858556324a03bc041070501d62968075992e01d66438075991a01d60618075839e01d627f8075994201d61dd8075803a01d63ae807598f601d664e8075992601d61e68075847601d66548075815601d60d080ae80e33284038c1a100e30f4c038c071041901ce6508073854a01ce15c807194b2327202acc9500ab0c8c02a405b991e016e0508066809f016c6464049991a01261b380498092013e027821280d310ac643405b80b615ba030cc8d00c302b4030c2a91ccd01660c7805980c2323202ac2c900ab0164169400b9d02002e005805580ee1132027c04f00ab01540fa4033991e00ce0508033819a00ca033cc8f00cf0a0416c406180ce0186159805b852a08ea025cc8d0097321c025c3330097015c025c06901110006653800197560002018c1b90063066c018c39d05b500961ec822a803b325c00ecc7b031500463ae82c6800b3274002d06b000b128407540018022000605b8001994e000601280018d2a000674e80018d36000664380019aaa000635080018d1a000607380018002001606580059952001613e80058bc6001602d8005992a0016018800585c20016647800596f200160258005822600167cf800585c200167a58005992a00166478005838a0016010800586ee001617e80059f5e00165248005811e0016653800596f200160258005834e00167ef8005a33e00168c78005995200162f1800583be00161ac8005838e001674e8005990e001664680059e3200161458005863a001680c8005854600161578005992600167db80059cce0016121800590d200161998005978e00161c88005850e00160e980058f3e00161b0800597ee00161f68005838200160da800598e600161ab800581fe00161cf800584ae001689080058026001610f800582f2001615f8005815200160388005823a0016792800584e2001679f800586ea001617f80059f5600161c68005837200161ce800585b60016002801d87c200760d7801d836e0076098801d80ce00762b7801d82de007623e801d842600762a0801d83e6036a002c01f000b0084002c377000b0bf4002cfaf000b0e64002c379000b4194002c3a3000b0a1c002c1b5000b095c002c4a3000b178c002c27d000b321c002cc9d000b41ac002c4a1000b104c002c009000b417c002d08f000b0574002d075000b056c002c14d000b) (ReplayFast.packedGroup 6 0x152006c019001b0034012cc97004b001c012c69b004b321c012c001004b327c012c0a3004b3554012c68d004b039c012cca7004b0144012cbab004b323c012c1b3004b3274012c025006b00a401acca1006b297401ac75d006b041c01ac395006b07dc01acb9d07cd00a664f8029814600a623082ca804b093c012c3bb19190036653800d80320036003800d81ce003634d800d8d1a0036350800d8d2a00366aa800d800200360068025994200960838025831e009664b80258eba0096200802594ba00962128025a23e00960e48025a02e00968c78025a132009664f80259d3a00965d5802582e200960dd802597f200961ab8025989a00961f3802586b200960d08025815e009611e80258a42009629680258a5200961ee8025841e00968cf8025991e00967a5802584b200960e38025811e00965e3802581a600962518025991a009678c8025992600967dc8025a0aa00960f380259f3e00961238025803e00967928025867e00961bb802585fa00967d78025872200960e1802586f2009600a8025992a00967f08025828600960e08025881e00960308025873e00960da802582ba009615f802584ae00960de8025875a00961a88025a0c600967a08025832e00961b580258746009617f802586e600967d5802586c600961c680259f4e00960dc802586fe00961ce80258362009616d80258736009682f802586a6009683d8025a0b600961d58025800a009683b8025932e0096848802583a200968369070802b23c400acc0b00290036653800d9d3a0036643800d805200360cf800d9cce00360ac800d9d02003664b800d8656003618f800d975600362f1800d993e00361ec800d84fa00360e4800da02e00368c7800d990e0036051800da33e0036646800d851a0036041800d86ce00360e5800d8776003664e800da0d60036531800d82ca00360b8800d83760036626800d86ae003600e800d96620036097800d86b20036012800d992a00367f0800d80f60036107800d838e00367a5800d83ae0036089800d825a0036251800d9f3e003624f800da2420032014c5e30053327c014c4610053028c014c2bb005308cc014cc95005305c400ec357003b2eac00ec5e3003b327c00ec3d9003b325c00ecc8d003b009400ecc8f003b000c00ec00f003b062400ec0d9003b324c00ec45d003b061400ec059003b048c00ec20f003b327400ecc0b0589006664b801998ea329a00bcc87002f323400bc009002f09bc00bd053002f150400bc295002d005610f83e8800f001c00ac2b11919001e01a8007803a001e00c8007992e001e17c80078d36001e64380078002001e64f80078146001e6aa80078d2a001e35080078d1a001e0738007994e001e20080078302001e116800786fa001e3ae8007805e001e42a80079942001e6478007991a001e230800785be001e0e7800782fa001e0038015808a0056024801584c600560318015805200562218015868600562208015993e00566468015990e00560518015991e00560e78015800e005601c8015992a0056650801588c200560be8015808200566998015992a00566548015980a00561e08015810a00560a780158412005600a81128083327c020cc8d0083321c020c0a30083323c020c1cf0083001c020c03900833284020c461008305f4020c041009732a4025cc9f00973284025c4610097321c025c079009701f4025c085009721a409d4039991e00e66438039839e00e6650803988c200e605180398bbe00e601c804187b6010201ccca10073177c01ccc87007300e4025c05d018101260008049993e012664b80499aaa012600c804985f2012601a8049803a01260c0804990aa01262968c8e80830f2403b4035803a00d664b803598f2329a00ec01d006b006401acc97006b0be401ac69b006b321c01ac001006b327c01ac0a3006b355401ac695006b1a8401ac68d006b039c01ac401006b08b401ac37d006b1d7401acca1006b118401ac5eb006b0f6401ac2bb006b05f401ac079006b057c01ac045006b055401ac035008314b4020c003191d00d664b803585f200d619680358ae200d6037803580da00d62e58035995200d617d8035829e00d61818035860a122200ecc97003b31d46534019994e0066646801981ce006634a80198002006664f80198d36006600e80198d1a006635080199aaa006600c8035856200d201dc32f007707fc1ef4035806a3232017c1a9005f1d74017403580a200d66478035990e00d6051803598e200d60088035975600d60e78035877600d62358035993a00d603d8035966e00d65318035822600d65ff8035978e00d61558c928033039c00cc6950033000400cc69b0033007400cc68d00331a8400ccd550033006421a402d834e126a011cc870047028c011c02d004700d4011c13f0047008c01dc1370077044401dc34300770394077401980323232008cc970023063c008c32b00230044017c2250585006664f8019990e006600c802f991e00be296805a8033325c00ccc750033000c00cc019005f1774017cca9005f037c017c41f1925006664b801998ea00660018019880200660078019831e006627f8019975600666438019993e00660518019803200be650802f808200be542802f805e00ee2b6803b830a00ee237803b883e00ee290803b841e00ee649803b860e)))) (q (q (ReplayFast.packedGroup 6 0x3254004cc8f00130024006cca1001b2974006c321001b05c4006cbf9001b002c006c357001b3274006c337001b0f4c006c00d001f09c4007ca85001f0964007c17d001f022c007c3b5001f0a0c007c477001f2f1c007c23d001f324c007c20f001f0c1c007c0c5001f081c007c241001f011c007c06f001f1504007c04f001f3234007ccbd01dd0036653800d975600360dd800d8212003603f800d81e2129a004ccfb00131794004cca700132eac004cc870013327c004c0a300131184004c37100132fe4004c00b00133274004c2cb00130024006c23d001b0f74006c259001b2f1c006cc93001b0a8c646400b82e2002e5d5800b8376002e170800b991e002e16e800b992a002e598800b82f20f2a002d173000b001c002cca7000b467c002c003000b463c002c69b000b321c002c001000b327c002c0a3000b4264002c695000b3a74002cd55000b1a84002c68d000b039c002cc75000b3174002cc73000b1294002d019000b32a4002cca1000b4484002c1df000b09e4002c1a7000b1074002c427000b1184002c27d000b0f64002c359000b05f4002c26d000b3254002cfdf000b323c002cf4b000b06b4002c1c7000b11f4002c1c5000b058c002cf9f000b04a4002c009000b41ac002c00500170b44005c32d0017002c006c191001b0c9c006c02b001b103c006c01b001b00fc006c1b5001b06fc006c257001b057400b4009994200262308009834e0026136800988f2002623e800988b600266438009814600260be800987b2002619b8009866a002601f8009826e002601b800980be0026029800987020026090800984f6080a002c521000b14a4002d18f000b467c002c1df000b0d64002c1c7000b1184002c1a7000b0dc4002c3d9000b32a4002c27d000b3234002d06b000b3274002d019000b3f7c002cf9f000b007c002cc95000b0714002c021000b0ddc002c2fd000b3ebc002c399000b0de4002c279000b45cc002c129000b329c002cbab000b0a2c002c1e7000b0d9c002c247000b01a4002c027000b06d4002c257000b3c24002cf27000b3cfc002c375000b0bfc002cfab000b0e4c002c1c1000b0e7c002c2bf000b0ee4002c2a3000b324c002cfb7000b10bc002c22f000b0e34002cf19000b1e7c002c1b9000b3c84002c179000b00c4002c39d000b0b54002c11d000b420c002c2db000b0e6c002c413000b0d4c002c0dd000b4184002c0050225000e00380038d36000e00080039aaa000e34a80038d42000e346800381ce000e64b8003801a000e654800398d2000e0e48003875e000e64b800398d2000e0f88003a02e000e8c78003990e000e64f80038146000e84c80039d3a000e6538003a33e000e5d58003838e000e23b80038226000e601800380f6000e1978003847a000e1388003950a000e07080039942000e89080039d06000e0148003881e000e64e8003a0d6000e0da80038366000e53180038862000e12b8003a2e6000e5f98003862a000e0788003991a000e78c800387b2000e1ab80039926000e16880038616000e196800383de000e0448003868a000e0b480038252000e0018009805e0026008800985860026033800983f200261e680098ae600260cf8009823e00262118009903a00267f08009813200267338009824600267a58009815a002608a800982ba002604680099f3e0026829800880073a0c001cc97000731a4001cca700072eac001c32f000709c4001c23d0007321c001c003001f323c007c2df001f073c007c281001f3254007c263001f2454007c43907f1000e5318003847a000e65380039756000e64b800398d2000e80b80039d3a000e001800f801e004e08f80138846004e1e6801381b2004e40b8013903a004e0918013992a004e7f080138ae6004e7a580138576004e04c80139f3e004e1f48013833e004e08a80138176004e7338013811a004e0a38013a0a60462006c0e7001b1a54006c001001b327c006c69b001b321c006c0a3001b325c006c00d002700bc009c0190027001c009cd550027329c009cbab0027004c00ac2a7002b06cc00acc8f002b323400acc9d002b073c1dd4013800e004e65380139756004e00c80139aaa004e07380138d2a004e0008013993e004e34d8013990e004e0518013992e004e0068013805e004e0fc8013831e004e200801385f2004e35080138d1a004e00980159942005652e8015864200560b88015837600565fc801586ae0056626801587ce005601d8015834200560538015958a00561388015950a005612c8015815e00561618015861a00560938015978e005606b8015847a005629080158a5a00562948015808600566468015804600566498015841e0056647801583c600561838015807a00560628015810200560888015868600561da801580de00562458015891e00560a88015830e00560868015817a005600e8015940e00565058015802a0e8200ec995003b0aa43704013994e004e5d58013993e004e64380138146004e64b8013805e004e0fc8013831e004e200801385f2004e230801382ee004e1ec80138bc6004e16180138086004e6468013851a004e041801386ce004e0e580138776004e64e801394c6004e0b88013869e004e0978013803a004e00980258ade009603d8025841e00962a0802582260096183802581de009609380258686) (ReplayFast.packedGroup 4 0x321c002c001000b327c002c0a3000b3554002c695000b1a84002c68d000b039c002c00500130024005cca9001711dc005c1130017300c005c07b00170cbc005c23d001709c4005ca850017022c005cca100173274005c02d0017298c0054009800a002665380098006002600380098d36002664380098002002664f8009814600266aa80098d2a002635080098d1a002607380098bca0026004800d805a0036650800d94ba00360b8800d86ae0036007800d84e20036006801180fe00466478011847a00461428032801f001c007cca7001f2eac007c005001f3554007c0e7001f1a54007c001001f327c007c69b001f321c007c0a3001f000c007c68d001f1a84007c009001f00b4007cca1001f2974007cbf9001f05c4007c321001f1794007c2c3001f06a4007c19d001f0f9c007c03b001f2a14007c259001f0a0c007c477001f035c007c149001f2654007cc9d001f0cdc007c08b001f01ac007c23d001f14a4007c46d001f00dc007c20f001f01341a3400d800e0036653800d800a00366aa800d81ce003634a800d8002003664f800d8d360036643800d81460036001800d8d1a0036350800d80120036016800d99420036138800d80fe058a004c5e50013329c004cbab0013321c004cc9f0013028c004c2dd001333ec004c2e10013)) (q (ReplayFast.packedGroup 2 0xb4005cca100173234005c3bb0017073c005cc8f00172dac005c3dd00170964005c48503f90026653800998e200265d5800985ba00261708009992a0026647800996d6002603d8009841e00260898009981600265248009862e0026134800981da129a002c007000b329c002cbab000b000c002c69b000b) (q (ReplayFast.packedGroup 1 0x321c000c001000b327c002c0a3000b3554002c695000b1a84002c68d000b039c002cca7000b2eac002c005001331c4004c1b300133274004c0090017) (ReplayFast.packedGroup 0 0x80039916000e34a8c9080033244000c0030003001c000c69b0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000000000100001000220000010020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000100001000220000010020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000000000100001000220000010020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 124, 149, 153, 168, 188, 249] 0x200000000000000100001000220000010020000000000000210000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
