import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12e8ac)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x173ee02a0)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x110e1a432)) (leaf 0x19e3346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x149e8c288)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x105e04406)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2b9)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13b66f280)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1388c0)) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15e6b5568)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 24 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(start h 4 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1005f93f0)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x181efc2a8)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1346614c0)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13683c)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x153ea028e)) (leaf 0x1111e9)) (.fork (leaf 0x1822844f89d) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1338b6)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14267d4f8)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18622c41803) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x14d8ea)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578ab) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 59 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 46 6 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12f82e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17aeee2a4)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13165b27a)) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e2bc4788b) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14685c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10960b414)) (leaf 0x1ca33462845)) (.fork (leaf 0xd219431845) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13ee76282)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12163b272)) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc39837) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1626bd578)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1035ff260)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x15787e)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x137e684ce)) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13783e)) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1498e2)) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e821) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10e615266)) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x146685286)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x128e4a276)) (leaf 0x1ee3646b897)) (.fork (leaf 0x1922a444809) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x16ced229c)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c457831) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 53 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xfbdf025c)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1776e72a2)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x12f65727a)) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x111e1c436)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14ce9228a)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10760740c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x63e)) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x141852)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11f637270)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1616bb296)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(finish h)⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 50 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1025fd260)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15687c)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x136e6627e)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16625c49883) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11762744c)) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x156ea6290)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4c821) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x10d613266)) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x144e82286)) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x126e46274)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1696cb594)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 42 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xff5f725e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e6f52a6)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13365f4bc)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x114e2226a)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x150e9a28c)) (leaf 0x1d239c64869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10a60d418)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1428d4)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x12363f272)) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x1656c3298)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 22 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 58 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x131832)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x18ff1862e)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1408d0)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11b62f26e)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x14a864)) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x10fe18268)) (leaf 0x1d236464889)) (.fork (leaf 0xda1ac3284d) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x148e8a288)) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13c848)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623c45883) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1706d929e)) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 54 7 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xfb5ef25c)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1518f2)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12de54278)) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11161b434)) (leaf 0x1b63346588b)) (.fork (leaf 0xda1942682d) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1458da)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x106e06262)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2bd)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13be70280)) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11e635270)) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d42a835) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15eeb656a)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 56 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(start h 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 49 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1308b0)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x184f022aa)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x134e624c2)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x148860)) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e821) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10ce12266)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21c434867) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x142e7e4fa)) (leaf 0x1ea39471865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x125e44274)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x168eca592)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 52 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xfedf625e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1538f6)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e8cc)) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14fe9828c)) (leaf 0x1d239c72869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x109e0c416)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13f6774ec)) (leaf 0x1ce394718a3)) (.fork (leaf 0x110197) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12263d272)) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x14c8e8)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 22 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x103e00260)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x18bf102ae)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1386694d0)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744c895) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439855) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x15aeae292)) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x134838)) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x144858)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x129e4c276)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623445883) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14f8ee)) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c457831) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xfc5f13e0)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1528f4)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13065927a)) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4788b) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1358ba)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14d69328a)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x108e0a264)) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31843) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13de74282)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x139842)) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x161ebc576)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 21 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 50 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x102dfe260)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1887092ac)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1376674cc)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744a893) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11862926c)) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x157ea8290)) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744c821) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10de14266)) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x145e84286)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15226444809) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14e8ec)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 47 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xffdf825e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1548f8)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x133e604be)) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1478de)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10ae0e41a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x141e7c284)) (leaf 0x1e639471863)) (.fork (leaf 0x1b22644b889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a8c4)) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x165ec4298)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x105603262)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xd619431843) (leaf 0x2b5)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13ae6e280)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11c63126e)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15deb4294)) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x110619430)) (leaf 0x19e334658c3)) (.fork (leaf 0x1da1b435865) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14968b288)) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2544681d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15626c45883) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1508f0)) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d459893) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(start h 2 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 49 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xfadee25c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x151872)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12d653278)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x11161b268)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x149e8c516)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x106605262)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2bb)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11de34270)) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15eeb6294)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 56 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(start h 5 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x130830)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15587a)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x134e6227c)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31833) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1546a128e)) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10c611266)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x142e7e284)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1b22844c889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x125643484)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x168eca29a)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xfe5f525e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x153876)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13e84c)) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1468dc)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x109e0c264)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca1d436865) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13f677282)) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x121e3c272)) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x14c868)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22a452889) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1035ff3fc)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1578fe)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13866927e)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744c895) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1378be)) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439835) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x15a6ad292)) (leaf 0x1fe3bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10e615428)) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x146685508)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d88b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12964b276)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14f86e)) (leaf 0x112a23)) (.fork (leaf 0x1622bc48831) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 48 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 54 0 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xfbdf03de)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x152874)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12fe5827a)) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x13583a)) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14ce92522)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4d897) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1328b4)) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31823) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1418d2)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11fe38270)) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x161ebc296)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15229c52889) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 50 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1025fd3f8)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1568fc)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13766727e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x117e2826c)) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1576a7290)) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c48821) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d613424)) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x145683286)) (leaf 0x1d239462865)) (.fork (leaf 0x13e2744d88b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13b846)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19224444809) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14e86c)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xff5f73ec)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x154878)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x133e6027c)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14785e)) (leaf 0x1d239c54869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10ae0e264)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14167b284)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a844)) (leaf 0x1b235462855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x1656c3584)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc558a7) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1318b2)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2b3)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a66d280)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11be3026e)) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc32835) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x14a8e4)) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x110619268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3282d) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x148e8a512)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744d895) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13c8c8)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x150870)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62d4598a3) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(start h 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 27 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 43 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xfb5ef3dc)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x176ee62a2)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x13d84a)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x111e1c268)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14c69128a)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x107607262)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2bf)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13be704de)) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11ee36270)) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1942a835) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14b866)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x101dfc260)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1857032aa)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13f84e)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x11762726c)) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1be36c678cb))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1488e0)) (leaf 0x1121ed)) (.fork (leaf 0x1c22844f899) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10ce12422)) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x143856)) (leaf 0x1ca38c62865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x126645274)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13224444809) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x1696cb29a)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xfedf63ea)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17def42a6)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13365f27c)) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x12223c46889) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x114621440)) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x15069928c)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10a60d264)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x142854)) (leaf 0x1ce39471863)) (.fork (leaf 0x13225c4a889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x122e3e272)) (leaf 0x1ba3646a855)) (.fork (leaf 0x106a0b) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x164ec2298)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 22 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x103e003fe)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18c7112ae)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x140850)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x15b6af292)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1348b8)) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1448d8)) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d88b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12a64d276)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x16fed829e)) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2d459893) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 54 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xfcdf225c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a6ed2a4)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x130e5a27a)) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e27c4788b) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11361f26a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14d693524)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x10960b264)) (leaf 0x1aa33462845)) (.fork (leaf 0xe61ac31823) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13e675282)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b817) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1398c2)) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1626bd296)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d22a453889) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 40 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x102dfe3fa)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x188f0a2ac)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x137e6827e)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2744a893) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x118e2a26c)) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x149862)) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10de14426)) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x145e84506)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x128649276)) (leaf 0x1b235c63897)) (.fork (leaf 0x19226444809) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x16c6d129c)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 53 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xffdf83ee)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1816fb2a8)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13466127c)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x115623444)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15369f28e)) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e891) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x133836)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14267d284)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x124e42274)) (leaf 0x1b23544a855)) (.fork (leaf 0x14622c41803) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x165ec4586)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2bc558a7) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 59 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 46 5 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x105e04262)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x2b7)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10f195) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x138840)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0x15e6b5294)) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x110e1a268)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14968b514)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1736df2a0)) (leaf 0x5)) (.fork (leaf 0x1e62dc598a3) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(start h 3 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 49 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c2648bb30bd22ed420a8adb16112f761c8869307252f4e5e9860697b7183409b8bc297b313345824bd7895212ac3114bd58c16179c2d6840f08020ffc5d68b0508be15fa5e9c3810d260dfa5e8cad516112f1e30b8123178d2f3e27d86af09e92f3657e8b089797126c3528498979305943064af595ea18425e3c2bb05552f165d68b50978705843064bc189aa10041b8832a977f134c5824bbd809e0d443054bbb847609045a8861697732c245d5845709412ede2848b08976b13cc57784f89767182c2f4840e976304740b54baf8c2e172435885c4975b157c2b08b04975712b42538b089753078c0ef84f3174f179430b4ae995d22c142b185610aaa185c30982b9054d2e961c286069747090c5d0c2d305492e7e16a85f10c152e6e2808b9a973b07940f38b0295eb2bd42738b9b8a062c225ccc3890c0d2e5e05780b1160d2e562c88570972709042ae861295eb18442718af509cd2e465a78b8f83c207745814b8d83a607545834b8b94722922593cb2711b12e2659388d6970f2c9c46a4b85964e234a5c1cb2711a12cae59587f097032cac3f74b7f96561fb25becb2b0fd52dee59587e8965f2cbc3f14b79965e1f825bbcb2f0fbd2dd659787dc96e72cbc3ed4b3396661f1a5b8cb330f892dbe59987c296db2ccc3e04b6b96661efa5b4cb4d0f6d2d9e59a875e96cb2cd43ae4b63966a1d6a5b0cb350eb12d7e5a0873c96772cec3964b5d96761caa59ecb3d0e3d2cc659e871c968f1c3c5a38b310e012d6e5a386fc96b318141a94b578c020cf25aac60301ad2d4e0d784530c252d462f284630afd2d3e1098206965b11242c8847a94eb29d45814b27919a2c444674b298e6a1cdc59bc33b00961842599c7bb161e1ef2597c7d707921f62595c7e5162e1f9a59cc07f0c192d2e3d387a50ef2193c3bd4b458f1e026c3c84b4d969a1e843c78791167e2d345a18b350f422d143a7875f0ee22d3459a8b410f422d143d187870f121de43bd876d0eba2d2c3a64b3f8ec619343b24b458f221e3c3a286450e8d2d365a68b45166a1d845a18753167e1d0c59d873316722cac5978b33166e2ca45938a47148a1b0a593cb270da12ca659486de966f2cdc3744b3396661bda597cb2f0e0d2cae595871696732ce43924b45966a2d0c5a08b3b167a1dd43bb87630eca1d7c3a787510e8a1d1c39f872d0e3e2d145988b2d0dfe1c0437d86ef155a1bb25a2c70f0e121c2c0518b44969b2cd45a18b410f161e343bc877b16921dc43af875116971cf439a86410e6d2d263bd87790ec6191c3b24b47968e1bac58586ec968f2cb43774b45871a182259ac755162a1d5a5a1cb41167e1d025a0cb4116862cd45988b2d0e221c4c38586ff0e021bec3778aab0dd92d0e59e872096832cec3974b3f967e2cf459c8722967f2cec3984b3d8e322c4c38d4b3b8e4e2c343944b3996562cd438a4b2b965e2cac3824b2f96662cbc37a4b33966e2ccc3734b37966e2ce45228a430d812ce659386ce966f2ca436e4b3596562cc43814b2b965e2cac3794b2f96662cbc3724b3396662cd45218a410d7d2cd659386cc96672ca436d4b3196562cb43784b2b965e2cac3714b2f965e2cc45208a3f0d792cc659386ca965f2ca436c4b2d96561b845968b2f147a28ec35c4b2f964e1b1a596cb290da92cae5958b2d147e28f435d4b2d964e1b22595c6d71653180c3694b278bfe1b12592c0090cfe002a591c0090cfa002a590c0090cf6002a58fc0090cf2002a58ec0090cde002a58dc0090cce002a58cc0050c66001a58bc0050c62001a58ac0050c5e001a589c0050c5a001a588c0010c56000a587c0010c52000a586c0010c4e000a585c0010c4a000a584c6050c02187a583c6030bfe1872582c6010c0a186a581c5ff0c061862580c00b0bfa002257fc5b500152bf623c800695f711dc0034af988ea001a57bc473000d2bd6238800695e711bc0034af188da001a577c46b000d2bb6234800695d7119c0034ae9887e000a573c43d00152b961eb800695c70f540034ae187a6001a56fc3d1000d2b761e7800695b70f340034ad98796001a56bc365000d2b561b1800695a70d840034ad186be001a567c35d000d2b361ad800695970d640034ac986ae001a563c32900052b16193800295870c8c0034ac18642001a55fc31f000d2af618e800695770c6c0034ab98632001a55bc317000d2ad617e800295670bec0014ab185f2000a557c2f700052ab617a800295570bcc0014aa9800e0bc40024aa7800e0bbc0024aa5800e0bb40024aa3800e0bac0024aa1800e0ba40024a9f800e0b9c0024a9d80060b940004a9b80060b8c0004a9980060b840004a9780060b7c0004a9585b60022549c2a100112a4611a8008951f08cc0044a8d83760012545c1b900092a260db8004950f06d40024a85833a0002541c19b00012a060cc800094ff038c0024a7d81c2001253dc0df000929e606e800494ef036c0024a7581820002539c05d000929c602d800494df01640024a6d80ae0012535c055000929a6029800494cf01440024a6580760012531c025000129860028023000d297e0028021000d2976002801f000d296e002801d000d2966002801b000d295e0028019000d295600080170005294e00080150005294600080130005293e000801100052936000800f0005292e000800d0005) (ReplayFast.packedGroup 6 0x348604a86069a3f02343034d1d811e181a68dc0930c0d34660e0860e9a2f2c2c0134d15963206f2689c25b0c25344612a86129a1f09643094d0d84de1852685c26b0c29342613686149a0f2c3c1d94d058292182a681c1c90c1d34060e3860e99ff070c3074cfd84e2185267dc5730c2533e6246860e99ef15d43094cf5891e183a679c5c50c2d33c62e48616964b2c942fd4cef8b82185a676c56d0c2533ae2e5861699d3171c30b4ce78b86185a672c0a90c11338e153861699c3059c3064cdf82d2183266ec3970c11336e586832a99af0e6c3044cd987221822653c3990c112cfe1c9860899830e543044b6f96de33043d787b10f4e1e945a58b3f19821ebc5a587a50f4e1ec41d286090f221e543bf8ca70ec62ce43b24b3f8c0e02dc3c787950efe329c59dc76300e61d92660ccc116761e443c78b3f16761e3c66c8cc119ae329c3c0876716c2325c5948b5d1662328c5ad86f90c6e1bea66ccb3b0f1e3304303877b0efe335c6534b3f8ef21dfc59f8ca699af1d8c033876499ab0474669c18d02d9310e4ba8c4312ed334603d80771605333e10e85250411333611f8b0299972c9416e4cc981561822663cb0b09020c4417f4cc584de1852651cca30e192cee59d879897db2fb45084cc397da283a660cb3b0f352ca65948738992f325c3a44cbf8c22113429a84e2997b12443074cbb8c22086410e860f089a13aa53fc0cd14fe050265cc93703ae24e265bc875083e21da65ac9750a0a25da659c493060a00cc3034cb187e604645848b19160d32be4598b4d116132b6441888510ea21dc434866510c132ae49b84af127132a6207860a96d307143074b458c1e072431a81c49693184c0d582c704ad2e865d08616966b181c04a863501212d0e107822704152d0630680f102e605a25d9c60b069a2eca5a6c60d0322065c30584390c112d96306817918492d9e1a6839097ff2ffc30b4b33878e0f9a597c0f118492cae58582fe968f130425e8b04994b32945a38b2b165e2dc43ea8b3316ce2d945a68b4116862cd43db87a50f721d8c5a48b450eca1d8c3d387a50e6a1cdc043837b0c0d2d1639e8751168a1d943b187a70f4a1d143a38099071618225a2c75f0e9a1d743b98787168a1e725b2cb650eda2da45a5878296cf2da45a58b670f0e1e7c5a687b8968f32743ff4ca59002203a59ecc9d0ff92dc65b88b3d16761e7c6528b670f112cf63da8b3b0f321e3c3c887b30f4e19443d24b3b994a1e143c18b49194f2d8c3b44ca596c62d943b74b6396c632946538b3b167a328c5a34ca796521cea652cc970e95328e38483150e152c6e45f8b1b1181328647c8b1911f531f663e8609133608c44ce4c7d933615344ce4c83990631f430989ed0b4627aa641c60f13d60a244f64c7d93d631344f64bed97da283463e8a0a97db184c5f68a0d1906282a5f6cbed0c2d2d7e5148b231455327e5188b2514652d9e5b2877316ce325c5a1874e96cb2d9464f8b2916bd327e64b874c96531cd4594860700921cda64ec7f30fea03d430a4c9b91d611944764c99828e182a64bc745177a1d1a64ac7a50f4e0ebc1d68b08992724c44a08943126e24e44958669124d324630784850a5a0c042474c8f96122c545834c8d93a609944ea4ac395862c22645c4e10c21322630b85c10d5a1722643c14b0c15321630a829304e1320e15e8c8198fa184a63fc2a90c2d31f62ed82c10c2d31ee3048395159631e61cf8b0898ef01f4116820898eb175c2a885ca98e701f41044c7188c613f2637c3870c0d31b6321814098d7053c065814298d3183409980fb031a0582633c2c302a604fa632c1210079318e309827b047a095a630c06900da2c0a62fc24f049a2c0a62ec27704fe188262dc611089a149425f85d718ad2b2e304839515960e4262ccb8d0385315e271861098ab15bc3094bcd89fa2f342794c5382a22c1a628c0470119313e4e9859513a9313613e8614989709ac30a4b93972609aa624cb93183d29de53b8b06977f13545df4c4789062c12622c3c516092fb65058a0d17da177c3084c438a1e142c5844c41858e07ba61fc4290c4530f6414883e987721d40aa887698731a141cd4c3789fa1a3c27b4c358c2a090c1498c1e986713ac3084c318b6230825e3c23b178d30be23185ad179530b630a824318570a5460f4c2989fa1a4427d4c278c1610d41a3840117c130960b1860c9847160c35085869843308430a4c17896a305a610c2690ce609b260fc2690c292c7e4fd8b1f13f930761df8b08983719840b14bcd959e2f3260cc9d313aa16642cd8b08982f0e8c2a74bd988c617945ec4c15815a1822609cb09088e13aa5eacbd50c153046104866b04092f561e38bd4977b2ef41a78608981f254c4b14c0d934a2c744d34c05942e3012605c44d0c25302633682aa980f08ec1534b2196422882602cb21143d300e2c7858d0c4530062cb862297ff0ab432f82a497f32fe41cb4bfd8c1e2bdc57d848c97f718340b2865d17852fe6341839897ef06c4228861297eb160435b858497d717945f54be197c2182a5f9c36906552f665ec84f297e30afc1544bef93a6098c4ea4bed94160b245064beb88c613ca5f4c60f091e1a942464be78a1a188a590ca1b164228725f2c48309a6110c2204be3878e15fa5eecbdd0c112f862f383c7081d2f662678bd897bf)) (q (ReplayFast.packedGroup 6 0x2e046028b8a9c2310745844e0f831a1822706c85310d1370e6e186149bdb185414a8dec9c170c4c6174bd18c120d3427c8bb517a23372704c6090a8e18241a6831319b1381e62a8ae119ed38163068bc30ca63382572cae515ba353a701ccd70d1e3302700ccf5157e34ba609c61115ea2e6c19b8c129bff0c0c1cf8c6e9bfb2e6c58484471a6d37ee30a80f11bf3185413d8c4a9bef18241ce834319b937d630b812b1be70afc6714df18c2211342f08c569bd737ac30a4def851a09ca6f6c61501f2307a6f5c0f90536307a6f4c60b078e0d342f68ca899030b2c6404de78c0e0e741998ba49bcb184c6e28dcc997f18442f08cbe9bc701ac0378b029bc316bc6844ddf96a606b43084ddd8c1e0a040188d189bb716bc6844c2b81d230aa6ecc5af052612626d9cbab084a36ca6ebc5ad166537561808b2a9ba703b45814dd1959633045608dc49b9f062c0b64c51805231426d5c611089a36aa6e6c61319ee33ec22483b91611372e2a985551609372613c8dc29b8f05d4038811d02d937162c8859316112cde59b86069b87342c32b8cfc999b08f46664c518c0e05fc6284dc18c26033c14281ab169219c46884dbf849609245814dbd808e351a6ddc17f018a042a6dcc551172609e43094db7844a14d43084db58ab2156c5824db397ae10845d54db18ab211746a24daf9b5e14a411086109b5f14bc3074dad8a521494293860f0c0e0a040188cfe96a72d4c227860e9b5718442928c56990b09e430a8237190936a63038d210c7e34726d3c95b12d1369649d894c9b47245c4944ca1922e24b258dcb1b1941368643d889097db21ec44b4ca396b621926b8c84f10c92e0e427886a96d72dac41f4b7f900a206a64ecc9d10292e164028814995f32bc5c28b7f1706238a657ccaf12312e166b78b851ae222a26b7cd6d1ade224a6b6cd6b1ada21f26b5cb5b1ad6219a5adcb5b194621425adcb6b16b621025b5cb7316d620aa5b9cc9d16e6205a64ecb7b193a201a60bcb0b0072009a58ec531163a305a647c1db096212cc0ec8c8e99630fbc08a8cb097e7133c1968b0d07fa0d245f94b5f8be61682641c5f906a92d8e16b80d896f32de45b14c9796f21e5464b8c830f592dee5bc8b7b16be1e5a58fcb1f17d9326e64d8bec9b3f27444ef4d9d939e277a6cdc9d113b936664e789dc9b2f26dc4e24d95936e270a6c9c98d16b936464b889829b1f25cc4c04d8d92e226026c5c95312c936264aa89629b0f24cc4a24d85926a25126c1c935128d36065b68922964f22745934d7f913e2c9a6bec873110d35ee43888869af321cc4444d77908e216a5b8c84910b93296652883696df329441a4b638f2a2dea5bccb7916c61daa5bcc7670f012e2e5118b8a9703288c5134d759aea207a59ecd75103932966ba8ca510412df65be88089aeb35d459e8b8116f22dbc5b887d29aeb2df44064d7396fa202a5c5ca2517152c8650c8b2097db28245f64cc3940e330a58fc9e9163d326e4f38b1e966327945984c7d93c62cc25aec99916b92ca64cb8b28981b26546068c7d133d303660689a896db23a45b64b7591ce2dd25bbc8e516ed32864708b7e995f2e0c6578ca111be326c4774ca1994223f2657c90712112c9e4578b26971322b45c44b8791562e1a58dc8a717092e0e6b88b831636229465788b496372c6c4614d71911e35be43c8d6d90c635ae4268ca3907a2d6e4138b6b90262dce64e880296f71eac64b4c9d990632745bd8b730f9a1ea45b54c9d993a1fda641c79316bf1d9c3be4b618df62d8264fc6f916c12e2e5c58c9f16be28ba64fcc9f146d2e2e5c58c8316be28b2641cc9f14692c7e58f89f9190627c258fcb1f14012cc659889f7190627ba598cb1f13fd2d765ae8c7d13452d7660689ac96532ca463e89a0965330344d54b6d96da2ca464d88f6965332844824b6d920e24425bacb7516da326c47a4b6d9942240a5bac907121d2dde5bb8b75193623ca5bacca112012dde483890c96ff2dfc5bb8c9b11e12dde65088fe96ff241c4854b27964e2dfc65788bc96ff2c6c4654b8997122dfc65788ba96ff2c6c4644b87970e2dfc65788b896ff2c6c4634b85970a2dfc65788b696ff2c6c4624b7d96fa2dfc5b787d116ed2df664e87fa992f325c5be8b7516da1f3a64bcc9d0ff12d865b08c9716522d745988b5b194535a612085570c25359e4f985af13e9341e2ad83b707f6341a6b2c99304362642573c60908660e5457383e894eb1854306826d04e203f453a4c65961a01346324d63961e03dc06980c29ac305cc06781409abf2c44243845f0881357630680f116c932ee10b8cba98d7085c30885d7197531b60a780cb18da31aa63acc750c2d2f965888be4977708dc5dd4bc1961a2f02596cb1916592e8e5d186169ab70fbc08a87a70f4a0ea41d28cb1017a181a6acc2ab0c2d355e58a805e9aab0aac30b4d53854a185a6a8c2ad0c2d353e20b860a9a9b104c3054d4b882a182a6a4c4110c15351e0f786109a8b2c442204d438ae2184a6a0cb1908f52c8e59182d89a7f02443034d3d8702181a69dc3830c0d34e658a83669a6f13a43084d3589ca18425accbbd16b12d561e48b549a672c440cf4d3189ce1842589cb13064934be24a860e9a5b124c3074d2b84ae184a694cb0f0185349e0f886109a4b07d43084d2383e6184258bcb1707b1) (ReplayFast.packedGroup 6 0x26245944f179e2e184a791c28716453c860bb816f0c413c7e25c85e909f13c760418b029e3712e430b4f1980e2025a78bcdc50772350a78acb4d1c0939a609b8e689e2708b41064d9580ea01e45814d659aca3652539c915123529a603080e7155530565b98b6b187a39744084cc98c12332431d8c1494cf299c534813e981b25e4767cecf130e3032537ca6f14e604fa535ca6b14e204fa715ca5f14ba1e9c3d28e2b0172181c75886089e2324dc3348938988f12146234f0f8a8a0c4c24e4cd98c12151466c4d4d9a961a546a64cdb86e20cb41fb8cda9e1b03ac0778b029e17252c0f1894894db04f453681409e13182c42f8cb71e0f21a443f4e138c0e1dec7094e1997ee3862745c5dd1d15314e0a78c5297a3077c15f82ae98a3181c10b860700de314256dc61705a6048c6ac4e8f8c163a3c56d8bd09e0b131c2658b0499b7132c1a58cda995b2214656885f10d13c0e2a88f019b8a161a77fc11d18cd2fe65fc860898eb179463a4efd80f2345a77dcb4b1c9a2c2277cc2670c413bde0bc810c9deb2fdc4df4ef3866a2c22778c0d119d93bbe29f84f296a716bc14985e50b11377e6ef8b530c1d29de0878a6514ed3bb60d48b069dd7162434b8582966f012459b4ee9850200c40854c5998b2183a773c4611a893b960628ee382fe04f2770c5ad16a131c629f8c709dbf2d346a74edd8aa217942e64edb924e24f449f8cab122a368a57cc21703c6081a697cd2f1c022be45844ed98c1a01c47394ed79046209408a8119160d31e61ce8c789dab042c53c810c9da71824660868d194d3b461898cc0995f02cc05a8620980f185c15c8c069ae7033c01580ef0215384e5bc8b7b1d2a1e3a731cb8f1c35359e2d584ab1c853a263088e891a693aa67548d671cc53aa63098d67139a367c7548e129b27359c7094d659aca364a606cd6518192d865b08d72963738dc58d4e2596c238dc7128caf12592dde71b8b769adb2d847128d6d112d2dd671b8b749b0338dc6c04b7d96c22df26bacb611ae9328e5b08e25194535ae5b08e251ad532767128b61193935be5b08e251add365e7128b611ada22425b5cb611c4a2daa5b9cb611c4a2dca5bdcb611c4a2dea5bccb611c4a2de25adcb611c4a2d6c4354d7796de35da5b8cb6f16e1326e6b38c9a963f359c58f4b319ace2cc263ecd6718f939867308d969b2b39846ca4b299aca2ca25aecd65131e2d72767ce6113652fde73089b496a72d4c5fb86109d9b03546944a65821629940874ecb8c1a185413c8c251a1602040418ccc9d9303c430a4ec781f603f45814ec59876220a761c60915460c1c63d4ec182f203c40854ebf9a6a1a6c6984ebd898613145824ebb8bce39ae2eb8e6a991f24dc64789389d17149c7454eb9862616b424c4eb790ea057c43b4eb58bd23ace1a284f69d631e9c1d287a496771d8c3b28b3b06de181a757cdc50aa2308a756c60d01f23aae0c58cde9d53313c4ec4ea78c1a06340318ce09d4b0a040788ea39a1619d46844e398a7e148a68dc0470092315a68ec6071a3a18f468d4e3b808605440a14c97858e325a64fcd490d3232a2652c47d09022c1259ec5490a7e30425b7cb6116de2cf472e8810967b2cf46524e618c2a26bc6b489b096c31f2406887ca9c4b38945b08e610c0e0c1464f4e258c1e327c01a8b609c6f38dc3088e251c76183a6b2c99313223a846b28e390c1d3a8673d86069bfb37f43084e3f8c1a018c0c98e3e9d23018c0778e909d3f03c414982729d3b00a413d8e9b819e042a74cc0711c353a5e3038c511c893a563d380b70f4939d673a85869d270dd41bb8b049d2300e4555c0291a2d2ab65568aab19b13a3e66e8ab919b13736309860f161237342248afb1a5d31be303839f157e31ba69dc607073e0c0c6ff86871a753a361d083a30c4537fe6ff86069d170ce462b4e898d1230ca743c60916120c2463d4e858c120e741a08cdc9d07118c2c54e818c1a03e473fc19317f533d62d18c4d0c252bce65e8af319e939f618280ef1a2d39ee73d853b0442183a73dc5370c2139e60158d169cef18241a68bdc9ceb2bc42bf4e738c1a05e40788bc89ce318540788e6f84f6342a53eca7d160d39b63078bab161211246974e6b8aa233ca734c2d3055d388e306818b1c45387e2798e1f09fa2b3c5844e678bd239961a684f29cc727346cf8e1313b2276c5f789c71391325e0238e4e969721d4213887696f32de45a58c969cc3327c0198b609cbf246c4954e5d9046044c4124e359c6a182a72dc34916093966281834309f1395e4de89c89cab10ac5844abb96660f1c55d4e5390460fcc4124e519096214a727c0cf0279393643a842b10ed392e0678d0e95b7352c56d8ca895a730cc5698c569c9304cc09a8b029c8f06245e44e45824e04a45814e43893a1a7c24f4e418612127271fc60d02f203945e44e3d90460fbc4124e3b91b62fdc46e4e39932236dc4c94e3791b62d4c46e4e35868a13e456b8d4a9c6713f456784f29c6317a41a68bb315b6352a55dcabb07d938be18986089c5b0ee42c98cec9c571e9c3d280bd017e2c1a714cb091736115c27f4e2792da25f2712c8db1bbe2372711c0f9178538861498cfc9c3f115c27e8af909452f6e0c68bda9c3b2eac58484570945386e10b82069c3326fc70bc9cb13b138561a686089c27326c63e8b211986))) (q (q (ReplayFast.packedGroup 6 0x36245c3889515ee20047e74c59805e31627abcef5139534b6243848916092bc65788fc70c2d2bc630a8aef15d613245788fbf1f860494696860d1eae2c645ca4f5799ea09ec629c6130b2233da5cacb9518a5374e0798dd295e32bc4309859108b63baa629c0f102e631b65328c6d18a52bc63078af104f21852578caf10a322bbc2648f569b43368458d4af195e2116c7754af1899233ac3078aa7154637142cc8af11fb208ec30a4af189923f0c5538aef15e22bac7e28ac51d1234b45ab833f190613dc2068b589a5b13245778aeb154e2a8c5548d2d1ef611545f28d451dd6183c30a8dc50b32184c13c8f7f1a5a3dec22a84c915d62a8c7758d451552145c5e64f7f99d608ec7ec8c330a222f327ecc61303563f62696c60d09923f0c0928d2d186e18240bc8ea69a5b13247e181250c0e2bac5768d2d0c2a18345538aa3186e116c3048eeb031a37143098f7f047a08fc6ca8e049fb30ae46894fd78356340a57dcccd1d8e342a629cc53160e01140a14b9581a2033c5ca4aed95da2bec7754b95972a184a7eacb3b1dae38ac60a4e2390ea055c43b4f07909630ec4298f069f9f2cec7e1812510722c647e78b7b1f862e144088e230c0e183430a81251b9d3f3e61e8823104a19644088ed71c562dac3c78fcf0c293f4e306818d00fa38127e7cfcf0c193f460c680f102f2018c0b64afd84760aec7254aef95de2bf47754fcf9ee63f0a61bc45b1dd62bf461b4fcd80ca082259ccf8b1a11388e5bd8b85102218545b98fc3024a388a5accc3716b213da709c1e90409388e306807d1c452dce59d86090f1e3ac45b94b7b96762dec7094b3b8ec61d9459d8b390c112bde42a88691f212bae5758af71dd53f2e7a2892e99171844299833919153f262d684a49f8f116c7758615154e2a8c6e285990c260aec11d8e4b8c2609ec7254fc58c22322c3558d3496f72dec5bc8eb10f2134b63078301090a14b46964fc38c160f1c2d68e749f83185411d8dfa9f7f18442928c329f7b184c163827b019e3e746668d0e9f770d3427f4fb981e23ede1408d089f6b161435185869f6703440678c549f63089c10882089f5f03cc0768b9c9bd3182c21a8de89f5b18340b9860d02562cba745cddf03563a2a7d5c31106e637527d4cb8710fe22525d8c60d02e62ec27d3c11d19bd3a2e7458610970f35d45c34b1b9aea2c6a5c4cd75171135fe6ba8d7e964f35d45934d9f86da14b42914ea9938e38dc4e58ea91b3e26f46c989bb189e27627d2c07b006e345a7d1c07100fa181c7a18e089f430ad45914f9f8c2e177425c8cf29c330a6c6104d89923624c46498d8312a236244af8d8d12da35944be8d991e4a38646c94f9d819e05cc7228041027939464418cad196e394276fcbc918363b7a7cdc2c702793e6664085d9027935a66b486149f2f2e7c16985809f2b185414080f11a153e3667686b31f1930a622b850118513e4e49b84b312713e4661d887e9c13382421a860899db137426c8cec9f1f122418884989f1b137426c8c549f170a0c67a860e9f1315fc35985809f0f0c2c259849a9f0b10d41e384189c4318547108655186937f65518aa71bf93e0e1e28bc49de73bcc3084f8196322c2253dca7b1a252bd60c18b4d19bd3bce7798af49eb718442808f5a9eff185414080f118953df60a9814d0c413dee1fd83fd1609383e7078e049ef3185c2688cee9aeb228c0c188a09cc339846ba8f77103135d66ba88309eef208c412865910213dd60ef8e1a9d933b243064a67886a299c3064f7382e601f40788cd49a4f32042eb8d269ee30ea41d58b089edf16bc60f4f6d80e23042766c11f048e3b327b5c04702fe04f432d813a9a4716bc149858695132d345fd4a87950e2a246914f69836634ca710c2431c4133ee3098d430d3a33ea5e3cbc70c2d355e2a48547040a299e03e860894d72c1c629804514d629bc5338d569ecf20045bf882d105e39744088b849d7f183403881791837183460d8bc89a6334c475f8f658436183a7b1c22d18213d8621b85430bd62c925edcbdb0c193d7e30681731c8a3092599c31316653d76306817518c230925f3c50917cd3d6e2258e889eb32e6c5848f5788b613f27aac60d02ea01c46124f538426082a599c43516653d4612282471e393d3e30485471ced3d360a0864302853d2e306807d1d0134963088d230c8634927a4c2c5164535e63068c250c92337a6becd7d1af221d443b886d10c2199442f4b6d98be354a5bbc6130bb231525fbcc810bae2b6a5aecb5d17ed2e1e5c38b769cc335d44194bf797ee398271bcbf713812dd65ba8e3716da24927a3cb7512413d165ba891e9653262c5944f1d81023c727a1cb3906de18227a0cb3906f2182278bcaa11e2d3be630681751c8a33826e7c17500e203e46e74f2b849a3caa6dec611058e36f2761caa11d853a9675286149cd739ac30b4ebb9d76185a718ce310c1530ae61586149b6313346d84dc99b921852659ccb30c1d29a601b8a68991b274c4ea8c8d1df13afe75f8610990b321430a4b57966e2d5a5bfcb6116fd2f06197834b1781327e64f860a9e7f06343054f3d8bca33aa79dc245048e2c0a79cc61718be338a79bc3031a593cd662f8d329e67175c30b4f31889a17842764f2f9b6a33ca796c617097217947354f2b8c2e35a4794c5e5175d3c9e13c8d0a9e4b) (ReplayFast.packedGroup 6 0x3adc81c87a70f4a325405d8b191829413e5bc8b84a09b24bc825c9411fc541260ef904784263f725d0cb9d17412fc60ef8bf09d5718340728eaaa08b37147414ff980ca3fe410350438062086468f4caf856632ba6d2c2cd1b493d3e3048313086a3d3a5b1cb63053941064898ca0a07f17b42318f88a02f212c4298b83202d40f64b7897ca077208c08b882499433284655900c95b708e415d8ada9a6f212c6b58da116b2365a7dfc5251f7e1a2c69b5039900236846cb8e4d201f403c4114d8b904638944124cd799ae18227ceca5314963e725bac60d02563d526bfcd7f16e92c9e5938b749b0335fc6c04b81964e3602590cb211701337666e8d8a9e1333744b04fe399ba257a730ce611fc52e2644d8b889fc320bc7f04afb95f618525b6cb6d0c2d3fa67f486109ff73fec3084bdb9e822f6a7e8c1371fa13eae2428faa9f8b33d47e24fb99f7218527c6cf8d0c25302e140860f1f1609ec6058be89c33386430a4f17954a3c5a7b0c5b31ec1373e08e8dce9be337c43084c199832181a57ecafd0c25330618a8b4d013a3302810d0211e11305e0778c16997f085c65f50378576338a58dc97d12ce25b2632c04118c93aa65028ea89b2f365c58d4af790fe2fb2810d02115ed3aa64b7897d1e4a2d747548ecf12f236264b3896a954718245518d88970f077c5a74d6d9ada2e1a81acdc50b113e9e30681731f4d40ce30681730256337a818c217171e081a817c3431a7140b608e8fd29bfb12b418584a49827304c6fe4e4f8576393a592c43b164940ae2818d36a05330f45c150278a7e3e3a812c60d026e3f4a811c60b0bda0d3421a83c7193d408680e887ea03f2b3c2764c1780f2305a80eccb710c13c367868c249db71de430388010c121e3c7588b3a9e23164422c858896ab3b0c5844b63853e2d8c5aa4f919f22182a602ce3713953f360b8816ca0231de44009011187a2c647e64f93926e24e47c98c049da70c247694fe59fca3c4476d501b8c1a01c45b25019925640325d8c18d1761405e7848c3b10fd2b160188ac4a02b22645c44dbf8c2e080c04080831b7e2ffa809c82d1fc140463bc8607100230f459d8e3d1929403e6588824a01b24f47f24ef780623bda805c12f02622c0a68ac1d31a292c5e1e085930772106c58b5009987a2152803cc3d1ae1335e1a08cd6a00b24f47f2895c9fd3175c7f450039b8a161277dcc1516323bea641c823104a3b5c58a8e249e1321547844d7382e635ca784c85f1e1221a4641500192d630327ffc895170d3ff661e885510d1364e307802f03aa2da2680c60f1a0618e46804d6f9ade2c6a70bcd991dea385c6c94e7f8c1a01f473f4d41860632f270ecb9b1c3a2c245d5869f088e35027fdc44d0bae2b4a7fcca6917393356031817519a92f965f2861298271a2c6094da5856635526d1cda31b493cfe3068af107f23cfc5e14c23831a01f45e14feb9fd6308a759c5031d653fde1df859b1f693a162cc8d4097b70db45ed86089847308c7424ff595e230940b9860c9be30ce46f84ff3810639127f8c80116752c962a58b249fdf37dc5844c2395462a9c6114e859d0a3a1a7f6caa31d0d3fae5508aa518453fa62268c5698a7184c2258c529fcf34647ad8ef29c4b0fbc1f98b089d9b03147664cd7954e2a9463c8cd70d0a3a1260ac8751e1621da6c4cc791d860c1c3478cd6984737142c48c2308b20f045844ba58782308a6f9c61703be37ca73dcc191cf62e927e7c60d02e2061c66f4d578a7e355a7eac599161130162588b089c8f18340b88e469987330c6024fcd9f9a3f525b8cb711f9e3622754cfcf1d512cee7e68b3b1829364e7e78d929b4b2dc46d24d759f9a2cec6ba8e249adb2cec7e68d6c9b172dc46c54c0f96e2303a651cb3b1f9a328a6b5cb3b1f9a35aa64ecb3b193935be59d8fcd1add365e59d8fcd1b2d2dae59d8fcd16d52de659d8b78987b3f3461e4b5b9f9a2cec5ad4d779f9a35da5b7cfcd16de211c42e4b219f9e2c82602cfcf18093f965b8894e9fc73f344224fe19f9a210a66ecb7112a137c62998df0987330e466e4fdf88c616226a8c6171aa2198c6714fdd840e192c1054fdb845a01f41024d19877e164c7da4e118836384260bc02b182d39ee73d8d189eff031c6944d45805601ec60b4be5819e0aec6954ddd8c1e08646ee4b599876217a641c881109635c25abc5d7008e18425bbc3b716ed2fb65f68b86958b0a140854f9b81923e6a7e2cc8104a6113467b4ed18c1215147684fd9889a3efa5cacf11124d3f3e50985ef14292dc64a48b71129212ec4a54b718c22078c4a54f6790de32b260ccba50d022e62785c15f02b62c1a7e6c83915e220ea7acc6150502370a762c60b10c221b47624af1825a18327e3c0710432081a603c61703be301a7e1cfc31f8e185a7e1cfc30c2212e45788aeb15de3f0c6198e890c0e08743088aa715462aa461b8f590c1215247e64bcf9b6e183a7e1c6151f863f1c30b4fc39f86116c5538aa31dd63714309860d010602046668e709f872bc422d8aef1f86134427e854918213f0e7e1845b15de2bc41028549179e103443084fd097225645a78fc71406244c5538aa31dd637144dd89671e1626144bb81251072285460c89c70c1a223474c877916f62d8473088451ece2dc442188591afa21b45938ec51b0222645c48f4513c2)) (q (ReplayFast.packedGroup 6 0x4192629c53318a52b663098aa10b262b647574cad84ee342279bc4ad1e6d2b6656c8d42a03b35ac80e4d9790c2365a570c547068613fa5f6cd69047633ca5acc03f1dc535b62118db29b47244c6d14ea1843a3a8274ec17f1d39405e2f3834108313816306818d1c923812753c60d02ea04747534c3d96f62d8440c9013170a30f480b884b1ad635b45ac8bec988f311c6cf4ee3819e3b8a53dca7b1a55332e11582d11995346e6078d8c997708645ce9064a017402c81b4c758c2e12e463a4f7d8a9208b47474b0782ba05645834da584863692605c9e118f92ffe11582089f6f03a47db4a698bc24182785c87f17113e062138f811e1541367a2904c9a9f0e9404b4acd8c1a05e480d807115e23b7a645c6a9191541b64a08cdc9a6f368465b8d369ff332ac48a4dc384f63ade0b98eb69de7185430680f11de62bc46e18ff920d9370e309827b02e630940418081199a370a779cef30c2a417c6f486089577182c1e38abb195332a45668d4e9f4b018c7394ef39de612e430b4da3924e32ac6d14acd959a3e9275bc0cf021d39367268eb7201d3fe630a86751ff23bcc53481e904be2ffa7fcc4b91de529a677984b90c2d3b0613d80cf1d813dd65a68a671c093bce30a90690c2a16bc305860d01e23bcc7d18ff49de73cb430686130c160f1c5dd8e7097a32f447794aa395462c22823cb8f208d370e30a80f11a152f462238e889b5711fc752860e9d3705fc74d4fa58b0e39d45728b089ac718340bc80f11d3a3d7a83ac23d1a153d767228f5c99b318340b98e451af138be7178cd8969718243c88b4aa0b30fcc1f44bf197562fc2834d0690c2608ec13d8be4a0d31854837861520d20a6c0749059089a41d40918d631f4a1854834907520b236ac0918d6301d20a6c14c828f089a05fc5e880651b863dd45348ff91f1609fc13d8b9d0a6a08446058f7d1976416c68d8c57006604fc6578ae09f4b181c2998bd11b863e2c13d8c0b060a0c0c1808fa5173a416c6298dc519ee15446e58df320a53e366298dc49977178465f8cbb08163e325e8ce0b0c1141d630a9069052a16bc81f860aa0d31854834906f849e09348375069a0b2113430a85af20d241d43038bd1195a077c09182bf173e37cc82d85511a323c1c7a18fac9e0f3c1c303853318a630dc5848d3b1bfe2cdc7d9860c9e0f40943044cad97a2313c4e3880116fa39845b78811103241d43bc8b7b170a3f8442c8d7d0c2a181c4f090590a6632d44b390691b5626142d789571be2212c429886f195a3c1c30487911ee640444459017202a3ffc6bf8f4719263ebc6fc8d0b13720a044898b71140a175c2a88fe70606302a649c80116fa204440c90750ef22dec5c28fe120b2181c83486151b563c1c30485af130a259c4f08bd10246324c116844d0a6640ac82d82051d12315c1978533089a07346998cd1161e03b46528d0b18aa302c1808dca9e0f41a483a881110021de45bd8b8516fa20647f08bd10c2a16bc82c8dab130a259c30389e11be2324c4008b7d1cc22164425885310de32b422685332056255c62789c716de35f465a903f10c23c1c5c48edb1afe3d1c83b8faf1bf2342c4dc82811816244c1818b711b8a3aa45025077839e16bc091844d20b608147448f43204a0c4c2a3846320ee417427884ad1d860e7c1818b129d5315447ef4b139f120f745894c9390022df473088590c0e37c4425885310de32b461d844d0a6640ac4ab8b6f1afa32d44938e0b195640fc23186090f2221847b990111e0e35c44458b891db636846bf8f47123a361c649892b181e3f8c8068d8d12ba3aa472185e51fd211f42408f89065e31125e8d0750c2a181c834905905a62f442d7829317ee11347449079204a18225e8c12317a141e6091854706262f2c277902520ef2f745a68b40a0eb185483190689c17151c705507388c6151c75c501d97da40746b64e4388c617942a88eeb1a32390c6e24ae1966e025c690853515c141c66e98d0aa0df183478e8faca0d318545ba906895a72b4c6978c32a0db182c2d7903e9c872eac721506b95422a8a834c6150c0e182c82f8f4e965325e459450678c1a062c7d34d63818a358a832c0651e25418e30680f11d7d407e7a3892e97e30c2c24f4ae186fa2b82721c30b1c852dd630680f116e936ae6d58bf10c2932be15b8cae95c3302c6854bf18c1a01c47d64b9f8bca2e7c5f84edb98763ffc5f6888b1ae23dcc76d4c559f160a0413d8cf718aa2b84697502b866a40aa5a5c85f0c16212c40888010ef22dec5c28b4b0c0d314e19a850309d93b360768ecca0bb2e6c27784f120b92d2e8088d7116953ece07881730256342c09e8f8b1f6536ae30386150c1a03c482c844d1f5a417c5c58f410102020c3048c5f1a1639c47c58c910a8218340788525089a3eb4819812b20be02040418203169a18247618c5f20b6342c7c58dab18a633dc2c98dc518f20cd480f8bf89b5715446e58df51b5541865828dcb076e315282fc60d01e23eb432490329b570cbc6d5505d877e3e2276aced5160d334e0b98cd2a0b732042eb8ce2a0b31854307860d1f5a2e2e040808318be3e527efc5e51fbd2c865908b8aa07f0f1c81f5057877e1602669cd9519a541566e585650ace414e1978c56a0a336cc6a74eb38d3e3aca60acdf30cee2fc281cc25f04ba354a5a5cda11696) (q (ReplayFast.packedGroup 6 0x29b453b4ec98c2e0b4c6044f23858a3c8a5d0cba10c2d40ae4ba81f912ed40be19a902e9c07380c3044a65819e2992562c0cf15892ac682b83bf18b2344a73dcacf1cf540be1ce8503205d2da65368d0e9e4f3c9c30a4ac38b5e422265ec69d1979350e6e285511a853d261118f4897fb03cc73c4e198c2a03e470c4ae395c633e45fe8ac2962739147aa4ccb831e0a5c6654b5389722be430850578b36415a595caf1026e37a2559c6170bde17b46aa81370c15341e1a2850309fd32165a68bc899cf339c30b4d1f9f16312a55dc60b0bda2aea673cdb50bb2339a7bfcb03199a3dfa720c4ad1c8134d669a8e89166e347a7e4cfc90c1e18541408c850c263f243078311091214fc23185ad094a12640eb8d07156618342f28b2b190a184c2a88311091214fc23185ad094a1264683860d0c2a179407f8d0905262d4c7c4903f07be182c6e8811d1fa52cae5958b13006a2afc109821916d218443038ddf0bae3a9425c85511f1a3baa642c311091214fc23185ad094a126468384c9156618347e4860f0c2a17945858279190a2ac47ef8b5115da2b741e3860b205603fc76483df20ea08fc78e8e0520c631ec303502b8c1e129424c81d716562c4c01a8abf042608645b48b090c0e377c8154ab38a2616b45594d1d80ca3472559cd071f92183c2448ab30c2a36bc231853f06220a045894ab38c2a183407f8d070a7e118c7e4860f156636b43098ab10bca13247528f9505023c7c6ed901b1fbe2d4478886070b260f7c81f8c7b1fa6182a6d6cab31b5e183c244861501fe09e46ed8499094a075c7eb8dad0c212c4e3078499094a2cac0eb8b129e3f2bc478f4ab18c1e35a47ca4d079f92183c6838fc90c1e2ac4244853f08c6132430a8fe70b5a12947c781d706e6181c10c8a9715323a4c3048f411e262ad45858b4515023be45f58cc89df3182c6eb8b4d1df1332654b8a991d261824306818d06e6181c5588f410c1e122458585ad1f1e12940eb8cc919ca18345a28cfd15063924670808b011233fa672c1d119c93f9e54b8a991d2618247a08e8099cb073c6724ad59ad215446fd86129f931834244853f099218547e485f70bea14842d68ad51fce18546ec860b1f5614fc7e485211fce185424483111ba93eae1888fab1bae3aa43034ad58c120c3c0788ad49bb3183430a818d1db23eac3034fe78b5a1834264853f0c2a122423185e5156603fc25284ad094e3f9c6ec8c211892184c2c985ad1d0638cc60e4fe78b5a2acc29f848908c6129425384ad1fce2c226ecc4630bca37641df8ee11f1235a46fc861295ab118c25284a7095a12ac25485e50c122b545738c211892184c2c983bf0b152b565848ae106862b546534ae789320a6c6ec83bf15ce30045fa4dd59baa2cac30390631db238fc3058b4d0c120d345564fc9899214fc7e4861509122a6454b852306e63a4c55886070c1216b429f84c90a463d0430684630932378c6b485511bf6184a6f1c60d0bca13246f18af11ab9378e67785cd211e18442eb8de31ce2184a7e4c6150912118c29f8fc909161834296860700e2145429585130bca331c07f90631ce62d947f3860b169a2bc41e38f6120a13f261888fc89e3f0a8c6774eb3868a140c2f484b91d663c7a848c5ef0bda2f1c305508f83be4192567cb99183200d43074c9782fe325a71dc11d02ea38ea81bd0370c2d2b5e56b8acf1a9137562408dd494fb184454f8aa5173612e469a4d61857604ac6b04d6d8c120db42a08bf89bc7093c1268de3054635725f5cbbd17d540860c18c24987b39844008b7c989b184c62685a4a03b407461e4bd18c2214cc5e85061a0c2184a669c11d19a52d8e2d78b629cf739ec3034bcb845a15242318bca96d72dac810500ba016185a5f8caa117e12c065808d6c9dcf154c7734f379e6e183a6d2cda50c2d3ede7db8614a087410c3034c15982a185a716ce2d0c2540ae8158610a0eb41d430a4d07850218527eccfd90c21302630b8c091aa5339e30b8cf10d5e339a6a6cd4d0c153e062158f8095b72b6c30b4f3d9e7a185a52dca5b14ae3b5a530ca6114ba3b5a6ddc0311b75331613d8cc4960b3eac58283bb1a0d3efe7df86109a1f343c53e810ea11b3714584845b1dd5422e30980cf2115421e843860ca1170a145a450898c2a307c32a8cfca10f3e5423f860ea10b0ed467d50838c2615442ec8de4a0834104307508184f233f26e4c615047a372283fc61504f22bea83ec5511e7939962f68e64a0f73b1c60f50798bca13f258ec5070a7a2c72631c613058e184c0d28c629e9309fc7a44d0388ae2f2c24d84b11a05390e3048c7916120d0c6534a7d94ca29f2589c03519fd417604f80969d532d3476c50778206040468f4f6983423da276dc6151ba63eba77bc2811ded31562ec8cf29e6b3cd45814fe78a7e179423184c91c653f5e30782791fad2dc664082bf19e13ebe30a8f8b1a15354664085d91aa1324e078860c9d933b246854ee7888a3b9a808c6070a5a34ea7d9c61707f2179c5d74d5f8aa2184a62cc5ad1f112fae29f8bea9d9f25ec7674a598c1e0a0452b8a5918b12efe5d68b05177e357a76ec5d909923b726ffc5af05260f142bf4c638c26033c6314d3d830605e469e4f0790a63b144378e50a07f16b481f4f658a6a3d92810cb7b16c22064809885516b6408461e5065842e) (ReplayFast.packedGroup 6 0x378a6d8c47d1b61354e2648e38a04f2c0c6e98e9c9fab37c47ea4bbd89721732804c8110f1e181c3bc8eb1193a4022801c23b0486400c3094b8598763ea2526c61514a229340768ae69eef080c4c24d379a6e212c7834dbd9b7a1842732c5471cc938e62968e389ab73a841098c5697cb09ec5f24be38bce2f8a821d0430c0d38ae6b890071c56403a6d8c4451b613fa62998fe8a013402441288230c121e3c6ad8fd49fc341b45ca8cdca02720045bd4df1902237c27f1d04b1fc62e565ca892a94cb05cc5324cd381e2334a5e1cb4d1785420611b829321013f564008b7e9fe7183466f8ff317f5415e2c090571fa92dee5bd90131fc23ddc5c24daf8a7e36ba7ffc5ef05a6162279ec4d11e7940a68148fa91ffe326661d8c989b7b085c6de4b458c121e3c7588c9c9dd33974809506781ca419a53ccef714f23ba25f8c5510c2e2fc46b48b452112097c1308bbd0c192d165a286150af615dc6b48dcb21120a4c8134b458c1a154430a8bf1168a182c1a58dcb1616185c6b48ded0aee0c446a980ff166603ec6eb8609173a2d345338fdd040a2a3c1178bcb0c1e04ac6d2903919c23c8467e4d539ad2154430b8c1f04c2097c6858b450c1604ac2a886171ad2354c5ce8fa31a52041c6124f2184ea3c825a2c6150aa2185c6b48bf10d660b4c5a281370c22354c6ac8bf703d207940f3907b1d8e09847d78d0b177a094c6e58b0b174234a47788ddf20d13b1661f8ec497e32fc46b4908897e3154430b8bf1207235a412f8c090c2207a4838860f089a3554640861505260a54130857b0afa15e42aa85770d66382c30481e703ca13cc27b85490a063874299860700ca333a70ecc571c3a15446b4825f181235546408617207218440f4860f089a315c59b86150526382c304829105160cbc30380651b4a0adc6578be90aa2185c81c8d6903ca079c76d4be997d200cc68e8d21042205f455e4e1d9b96329454f8e1d1db60c445858be9155e0fac56f8f7f19d92fc630685510256185a838c5510c2e41c4095860ca0e335a42a886172072079c0f290709933217c8035071a0e218525decbbd06920d2c304860b031a04dc64c5071850241c26f8cb7910323f84400904e9917184422685e1191637c252fcd7714bd3f8e4a18fe29e13250c7844cdd928633726c1c9411e113d1e7a38d8294af3d1c4984f459e8a360a5c4c88117113ffe4408ffe987b30f442b501d987a21625b7cc3d16dd39867308856987f398442c4b839cc22dba59dcb3b170535c659d8d7096ff2cec42a4b7b96f62dfa5b0cb7b16c12b665528ad895bb35a456e4ae795ce1852786cf0d0c192a7654e8c3e96d72dac80e4d4b8ac2352a842c555210932b66568614a0fb41f430b4cbd997a183a52eca5d14ad351e2eb8d46956717945594b5389922d4a7a4c1851e913e967d2860c953f2a7c5f84b8b97161852632c07718c930e661c86089e3f35a478f4b5b8c121e4474a8b5a9dcf120c2638ee69c7311fc71c4fb38aa23eca52fcd7d14bd2c9e0ee8ec694d705e45354a5f94be2c9a5bccb7916c13be6305886118763be269bc60b10be32dc77c4f85869a17b47c24d3d8a660c0469e504382f2410a79ac4651e6935ae6b58d369b47368c3074c6583c2319259ac607166a2f3c69f4add846e2eec56e8fde9a970f147704ad197ae188c2d484a29b2f09ec6e982729c3f08641044b5195ba2d426d7cdaf1c3d34de69b8d969dcb011c7724f359bbe3cd2564cac915a2352a739ce731a1d3dfe6e98f7e9ce72a346954cc78c2a08ec7ca4b3381f203fc5994ddd9bbe11346ee4ed5834e0a0476a4ec99d92185a740c60d00c63a026f1c6130bb215448418b090d3a3c5a6d7cdaf0931347668e86069fcb3f948064aad9c0e2b4a71fc4d10c2d2fd65288a4b171e2d3a83dd07b0c29300676e86129767182c21a83c317652d9e304854116cd3eee2f68fba988318440208c40a10b164c8424b23858a060410a8b22994f15242a2820a95cf33346fc4c67808e319a60ec5ef0bca3022624c22d00fa077c1064ea9884e05543054dd583d212e46714ec984863b22656c28d195935063088d4120d132ce058802d012d35066ef8c569b6703a45c9827b0aa2184a6c2cef304e529ae0788c1a94bf3c1c80a4d39874e34e2728cec51ca221b466accd510bd3c360b98f0c95c3140c5704bbf9d42081a7c1cf83177d2af614582910c4133e62eb8ac50c252b8e3078a9f06062b8c67c8abd07d1295e52b8a5f14d53fc67f88d7096732ce430a4b7796ee184a712caa9154a38927c7c4630b5a3e3a777c4631ddd360e6c18d85172a24ba61fc54508be34b424c4b338b5a2cca5c2cb7b17092c0625584a9160230fc6d94bab8c1e2eac6a08e6c997b32f46594f919f223ffa79bcf37095a0c0c65e4fab9032404a6ecc4d109923f6a69ac61118663d9469a4cff96122eac2598fd69c9303c403e8ff499cb061c0c78620999316bc7dc4eab9d5620446b54ef990da220a60ac6170256305280cc927195640625a2c617026e3b225b3c609086a2d9a55ac823104a0fc41fa8622953335a46854a979ea231ea6b7c84b187635ba7f6ca9f1fd93f9e6e2858a9fdb2a847f64d4799022d5c6a34dad9ad216bc12e8588965b116c5778aed165936be55e84a29e2315447884c7b8c2a0a4c60f4e05961238441a2841894ef))))) (q (q (q (ReplayFast.packedGroup 6 0x324c3078e0b0c11324e303860d01e22e4c1408ea51532324c7014f279d8e3c9a5c9cb930c2940b6816860c97632ec43064b938c261834078817304f641d47f98b4d1726184c13d860d01e23a8a5c9cb930c12309c040808315f5309e30685ad02e603c45978c1b1ebe2bc43058c271616179c1e38bad1a1a370a5c9c60d02e603c47f98b4d04f616b47b98e490c16179c1e38b931952416475b4bd197362f42532c6130c1a29946318a729a1b41646544fbd8ef22d844258e612026223452f8f07202a361c607892710a6181c4b38cb509723ef4304878f1e9e0c4c75885470c1621846868c3b10d22bdc6d0901f20da24746c6892b1fca360c7138fc91f7a18245938a9a9f93271c7e485ad0bca118c7059079130a396424d860f0a02135c26f82131e4a2d744f09035058e09e40d58ab119fd40d630989b90aa2313c81a8d9b18de3d0c5c34b279d4a183254dce0b0c1d3ef682f8fbd08c617942d68c0f097218343038a9b164e14fc6388f8f1dde136c7c18bc1158e182c735807d17d52c9e306807d04262d3c5fa8b2703ba182c7638db917c52a6e7de8a9b0c1640fc30982c71f7a183403e860f178a118c2f285ad181e2f8c75983c71ad2415c7254a9b9ee618327ded05f0c1a3ef47b9860a9f7b17a43068c0f09723ef47248e6a9f7b184c7de860c97ab118c2d6853f0c2e04ac6f98b9f1ad2316481a83c51e093ef611b8e709a1b20046b84abd98ba2af46864c0f8c2a303c308860d0c2e04ac8378df2981f303c7de8bd515362e6464e860a953718247e48ea50c193f261898d4b0b5a3f2454d8e5a993b18340c6811d168218525ccc60d1d4a40fa560cac11731323662789d8981f181c5ea8fbd181e1852786c21317ea081c0ee8f0c981f303c30680f105022a647528fb90b5e380a5c2cb8510022cea701c609062618340b98f4f1fbe3464305859118363e9c63c8f43169a380a607c6110c2a183403e821301e231cc5a78bfb03ba029473c8cd8964f183408e8c2318ca2c9c7ee4fbd9f7a1852826cc4f1de93ef67de86091c16183a7dec60d1ee6181c3058f4f0c162f5481f85e91f7a132429f860f0c1a03c40b9847f0c0e01f47248c851c6a3a8c7c58bab077a2b942d685511d053ef63078fbd1c1618227dec60d1f7a04747e94fbd8c0e182c7a78fbd137226144ac877916c2212c73090131e0e223480a904d14be361c607860d0c2201f40b980f11822259c6c88d6516462f240ca8e470c162f5481f8229191a214c40880a70f2202843d28c9d1c9a40644ae896b1af63c9477a905f1696368c6d38ecf137a38dc4ec8b1f1642330c4f08c7c9f7b185430680f104f618441638f9d17aa342c83a8ea3199a020c539903f0c1529de1ce8c189563179423185ad15bb2b745584b2f8c1a05cc5974f7f975a34ae2d68be297ab18543068bd50c22184c16380810106333413d80cf18c603c40b98d2b1c8a3dfc0d48a76970b2e147264a658c260b1c13d80cf18c603c40b98f9d14ca042c5318ccd1f7a39146958a7f14da3bb2620c61103c231025f5c4c908c617946a585ad0c1a04743098279031a2fac5fd8ce101fa03ec5a48ccd15ba2c346968dae9693184c0d582c7169229ec6898cfd02722a4c6828c87152a2d8a5eac6130c2a2f5430b823b0c22318c0ef900b01e639ba5eac6110c262f5430a8c6314e52f3623185e51ad22b747ef8b3d179929ce163860d023a3e747864bc586162cf46174bd597aa183282cc30b20b12f5630a861101e2318c7af8b0b0c1605cc64285ad17aa184c11b8e7097ab2f541e3834b178940a64b38d9112d635ec5bb4e4d90be21a43058fa91c9a40a25dec55117793e7e30b85e91f3d2ef62ee83f90bce2ef2533ccc316412cc65988ddb9bb6299a5eccf57189e2f626c1cd8314e62e52836d06d1fc229ce6558a729ff334e46068ff89a2b3454547c1f703f618825eccd9917b13fe66028ff89ccb118c7324a67953a2c8270bcd8d1c4e359470b4bd99a723fe64ec8ff91641396e2a38e5b17b13fe663e8a9c9b3b367477a8bef138d35f64de8d7c9b0f249c6c38ff91e892dde6b28f251b3736647ab8c9b13b22c8463e8cc29c6f38dc4e64ef59dea366a6becef5139935ee4b7897e9b2325b46c84b6f96de35ea5c1cb831af937365b78d7c9aef35dc6be4c9b9406326a58fca03163d330e5018cc29a73281464d4ddb940a2c7a54eca051985400e6b490029e7b3cf430b4ae983c62ba279bcf370c1d2f965f286129fd33fa43084c239846183254dca9b153940268048608a0cf419c3064ea39d461852840d0810c292cee5bf8b3a964709fc5915085a10a184a649cc931bb52dfe5bd8b7e97cf2f9c69c4e079c0e373280cc60f122640626dacdb516ed32ee1278cba975714b45d5501789361a9c24f4e119c22405a826c9130c1e249c655904ca033246c80c4f09881233ea5cacd83172a3c225cec927203e2cca680cddf1a01375e43b8ea910e92cce8258ff91fc5385e7928a051c2d2ade16782ae9cd308e47344e2d8c2e17947cf4de59bce2ce46f24bbf8a5a2efa774c8191dd12aa611d8f269cd3077c15c8e68a08f2954823500da01a3c22534c613089a29a278bcb9b1e2e2aa47164fe392363f8a81ace3320692ae655c8ab69fc7295c7f14e6f8c2a08ec7374aa99ad2347a55bcab717312a865508aa51552) (ReplayFast.packedGroup 6 0x38847e08aa116862fcc76e83fb188d2d0e303860f16e6183456a80f11f9e3f4c0ef8b431b1e2adc2a4824f049a3c742f28bbf17862cb47f7836b1cb5332e30a8d7b0c1a18440ef86070c1e2dcc603861318fe332c0788fcf195a37cc1078227041a02040418c5f1fa63f348438d1f158635448448b6d17b640442968ee70a82367c7828301061a2bcc72183bf0b26118c7cb4f058996317c60e81df1e0a2ba48308b0f1e6a37fa6f9c62118ba37ca7e6c0f11996077c5a18fcd1b1e188462e81ff1f413f365a18207042a339263fc2b1059e31fa672cce51f9a18826c7c1df1686363c55bc0f11996077c55b8c5d1bde18846f9c2151f4305ec7d04fef8c0e34ec7f74ab785622ada6bdc61103be35ec3048b731be6182c1fc8f070c1a3f0460050838c26420c78185af16713c1e7ed860c9af7408c5b94df38c2a184460386130c16388481f506fa0de37ca6c4cd891af539564b38d909d533aa472a4ba58b262e927f4c61109723fa25b9c77916c2212c6cb8913111a2e0430681730c1e298c73086070c2a417c7d680f10c121e3c758880116f62dcc78390151e8a3ef448d8a571fc230543088957089a14cc7f1906f185a3fec70b8dd7154a164c6d0904112ba40f44c28f77206e338c82d8faf1a163f148428c911b962d1c8294e178c1a1854078906f1f5a30b47fd89c7111a1de45b0884b1cc220045bd8f07202a244c82f878f0c0e18247588b731f7a30544ab8fe30c1e365c5c08f451236295c7f08b41169a27845318fc11372313c3088f43196a41ac5cd8e170c22080c25b905b1fb1385e4c289671c2d30b663d8c2d14bd3fee306817314c63054303860f0c2212e47f48b370bae14cc2268ffb0c2a41bc82f8fad1e8603c45a085511c9e2d3430a8d1f19ee41ac6e2503d996a40f260acc150c2a41bc6f9906f0c1a03c47b78a630aa2417c7018606954b2a947158e3d1d56217a7dec80116fe212c5c24df78c1215046fb4c158c2a090c30680f1182a31ec6168fbc9ff316bc68c4d8f849a093c78e8c10a07b313c4e389e1207a363c4b3896a9b1f3c946c78b5d1b323fe272dcd4b1b62396a531c61314c63d645754c418c2206ac6204f599eb2185411f80e91f6e37243068e7902e63c740888bc89cf318543068ecb1e3a39e47224d5386da354a769c39f1da52bae575860f0c1a298c3098e191c152bf61148afc95d718543048f4b14c52ece5d9860a988f15042648c469d6b2bc46f44d979cc22e0a531ca5f0c2a298c3068d971d6931061098c409b2f184c11b8293058e3e746318d9695df2bbc5758aec9d6b183453186150c263ad45328b690c160f1c6b48ee09d6b185c0958c0695af182c56b8eb496d318346fd8612951b01f41168c1094cb18545328a6295fb083c1064c65823a31947638c2297cb0d0c5fc4a638c2a298c30b8be50c1941ee0f381e520f52f96309823b17ca2bf4546827b019e0aec09580f102e62da2765c0f102e63b2a531ca63181e3d3c3034a638c2a184c13d80cf0c16183407881731836042c531808115cd2bb622d8aed1d09303e30a8c0f14be184c11b82932111303e30a905f181e0f1c2f3861314be293430a827b019e1844303860d1bf62b54078817319a608f40858d951fea32146448c770a4e30945d785f519b204a42e88c1714ea30c46918ef31cea32a45728ddf04a22b8a63bc0f115aa184c6fd8c7709723a846108c3117da348c7798e75195217442ea8ae51bbe09440df8ae395c62bfc626859f16be169a607c6151926182a669ca4d1bf608f46694c938c1a04740c68b4097670ffc5d9504b8ef2412c3034b45a05a1de45a286069b83184c1638dc094bf1de45b0884b1cc2404c4468a5f1e0e40546c38c93181e249c4298607178e2f64304878f1e9e3ac43058861187621a47f88fa91b42407c836891d12563f946c18c050c2a405c30b860d02560b4c6df8b2ea02f32d46c78609062627842d68463202e151c7c7860706da12dc2938f4f0c1632d430b860d0256259c7138b29173e2f5463884df18dd3016493877916c2212c73090131e0e223480a88530c0e2f647a7886110d2182c61d8fa9203e297c6c3906d181e32d43c786091d623fc46d0891d12563f946c18d8f178e324c30b860d0256261430a8c051d922b6c4ab8967137225747138d6512d63c9460689bd1c6e41346468ddb13c231f2602cc930c1a2f1c5ec86090c2a261430b812b138e313c705860f12ce30144ab82bf170e077c04080831e7130166078cb5111a212c3bc901310a6181c5ec8f4f10c221a43058c3b1f52249c5b08e611e0e405480f878f0c123ac47f88da1123a24ac7f28d831c4e297c6c3906d1b1e3c945ae8d99192625744b58c0d180a276459889d7139226f46b089b897b3324c30b905f0c292ca623185ad12ce12dc2938cb50c2e255c4ae896b16522d745ec89b9057608ec82a8ab30b2615ac2b48c591b5e315c1e2832f1a592f664e38bd8978f181c5e38f4f1926185c82f8614978f324c309860b1ac3185c306812b1ac218545a08145178d415630b8bc720aa3ffa622cc452005412e304878f1d623fc2599c927202a3f2c599904b1f52375c6474c999e1632645c44c939926185278ac6091612390c1a18f431e2a2f72649cc93181e2e4c75d8f4f0c0d3aee3068e4920be12e475d4c938c161834078811d1846)) (q (ReplayFast.packedGroup 6 0x17646cb8af10aa217945d74e8f9aa618446cb860d023a2a3481186089ae31de430386090f1e3ac46b84d5394c6365c57886070c1a04ac08e8d530c2a3a3c79b8a5e99d3185c6748cee9d1f3a3c6cb8af114c61834095811d0c16354c09486070cba185c2f484c90c2a14fc81f82931e76183430a86170ba61ad467785f701e231ea79dcbaf1ad2422263dc6150526183c23f860d00fa14b463d8b391e7600e477e8e7d197a2c0424b8edf1c660ef45d54e8f9b2e2bc4306812b0c2e047430585e91aa61324303860906da10d42a0834d1d1d354e6cb860d023a182c3038d531b2e18340958a6315e23fac5468f2d0c213fae3038d970c1a04747a7860a9aa7297c7a78f4b0c293cde7a5860f0a5a11fc79b853f0c16185c2f484c90c2a03e4304836d1aa617d42fb8feb0c1e18241b6847f0c2a03e414a8ded1ea22ce45448e311bee2eaa7f5c55108c633cc7f58ba51f76173c2188ad1163a2eda57ac59119052f4630884b90bae2f42674c6b519d1365e306861501e2365c57a817314c635ec30b860719be2cbc5a68d791e8608041018609152e297c65390671b66182c6158feb8c1e179c7f58cd719ea3782615cf5118552a5e57a860d02e618540788d791b2e2cbc3038f4319be2d345318d7b0c2e2a5c2a88df720d617946e284631dd5335e307852d08fe3cdc66b8ba51cd9365e57a860d02e6181c6cb8a5f01ca419c66f860b03263d3a6cbcaf514c6313c4c2860d02e62234489877916c2212c6cb8b811cc235ec30786070c2a03c45978cdf18fe35e47a1808301022d347b386090f1e40547588f451c1e30ec833881120d62d145c2891b14ae3f8462989591fc627845738a971372271c814895d19423684825903f10c1314e040808301e2185c2f285510a6612e42eb844d18a63e345738a9719ee2cb459c8ff91611383e30a860d02e603c46bc86071e9e182a7d1cb7f10d12bd657a860d0c2a29346fd823d1e3a2cba57ac6131af6185c2a88af51af6185c7d186070c1e184c29685d90c1a18540788e0f1b62181c7d1860f0c262bd47078d7b0c2e17647e986092022150477386150c1a03c463d8f51165d3b9e5508ee70bca2ebc7e18f7b061a3c526d8c47f0a7e36c471c8f370bea17dc7e9860917e60c4c53b8d6717720ee45828cfb0b3a3a34768843307c22f5c7874af58c0e1834305861501e23d3c0b98d7894ef29dc57a8aca99cf3f0c5d74e0f8c1a3d0c1b68e0e9c73185c6d884c91c720dcc1b88f7b19cd3ece30b85d91f653e8e7d18e6f130a35ec30b86130bb226e4446860d1226183c3bc8b610c0e3f4c3048c8b16e6271c5508c4f183a15447058b2d0c2a03c47e789e11bd6312c60f901320120a5c61f8f671706360480a8f4518ba3d0c7ba896710c221a47c8891b14ae3f8469d853312b23f8c72a8b772056389a62ec1cf182140ae4ba8977205607f462e4b738c1e3e8c7e98b731c1618225b9ce6f0c1a18540788c7a9f47182c3068fa316e53b4e76986089cdf39bc3078d7b1542185a737c60f1cde3f4c3048e0b0c0e183c3098e6f1fa61824758878f13c218546b489851af6185c2ec89b9111a1834489877916c22fcc6f38f431ea2271c62785e5165a03c47ea86090c2a184c3038ead1bca060c29c853114ee2c24835843b08660f941f18fb49fab404c7ea8c3f1ece2e0c6c090151e8a3dd443088691f22246c52b8fe112ce34ec29989591fc639545bb8e271886151c2318d4b0b5a32946fe4de7965e185269dc6090c0e31e43098d3b16120d0c6f38bf9085a10bc2a5853d18063c227bac6091eea41ac2f383c721062a9c7084de59a7618543068ead01f20a6c0c18de49cdf18343058fa316e72cbc30a4a7794ee181a708c3f91c2135ee6bd8b730c1e39bc8378df90c2a16fc550860d1a8239a42d68b509a832a8430680f1047635025a8cb511fbd37e630a8df90c1e41bc7e986091fd2382a6fcc23b0c1a03c46fc4fe9a0de35ec7e986090c0e183c5b98e6f0c263fa430a85bb0b7e38845968b4318f214b42a08521202235b47f7838f1e2941be837905f0c2941be3038f4f0c1529de1998a769cdf183430a80f11cde183c5b986150c0e184c8378c8a9f6b300c7da4d418c2a181c3088fe9067214cc25c85dd0c2635046624d4d8c160d1420e8d4c9fd3184419c8fe898b316b42318d19077e35a460e8c589af718546bd860f20be382c3044c7f8ef2404c4294d7b8c1a3f046bd8c7f1dba2dcc303860f0a6612e419c86131e6214042ee844d18a6183481286090c2a03c46f183031a762f4c7a1902098ff183476e86070c1e35ec2998b73067240943048c7f096e0db480886151f8203c430985e1089a3c5c7984c7f8c1e2dcc76e860d1f82183430386131916077c30a80f118fe3f3c6568fcc9dbb18343058b731dba35ec5de8fc10c253b7676e86131f82183276ecd7b1dba12dc307844d0c0e2dcc2f08c530c16336c64586150672077c6038d3d180e077c307844d0bc214cc1b6851f0c1a1824624822d03da347c6718e011ad2381a69ec60d01e23b9c8118609045a35e468f8d3d20c1347e0788d1f1672093c1268ef31e3a07ac1064edd96e6183c3038c8b20461824546860c9997408c3044e11878e10d47084d899b123c926bdcd7b19963f4c3044ccb8c1a332c7e08612999735ec30a860f16e61844665860d0c0e) (q (ReplayFast.packedGroup 6 0x3b2c3098f2915e23bd430a4ecb8c1a185c76584c91e261824811811d198e0b1c3038d971d16420430a827915de2b5466480cf1fee34646884f138c1a331c6cb861504f2084c03e8f1303ba07846b98afa9d9718346638a8d0c12408c08e8eca95df0b1c30b86071b2e1324745861504f2033c303860906da15045f286170bca365c30a8ad519922d045a6906b16122bbc68886170bca3ca42a885d91f852a8e303860906da15045f286170bca365c30a86131e5215442ec8cc916823a9468c8b4d1f862a8a5f7ccc70c1936466c88bef181540c610b90311ec600a455582090c120c542a4834d167e39dc5da8f711b51392e72583c70c2a17b473f841b01e22b3273fce4b0bda259c73f83c70c2a381465b807110222eec30b8b2b045a423c3088957196a384c0bc80f11c423f047e88c85138e184c4dc885f2046327c62785e11bba2dbc3c883451be22de47288801209e333c30a8e9119763e52667c60f1226333c6458d81182630cc3bd8cd509de2d6c7858f891c4e16bc4c28b3917652cae5dd86171c961854702860920462cac5d18fc1207e184a5ddce051c960fe45dd8e9115aa2d4c7e08a4d1f3e2fc25a9ce4b0c2a01c47028ad516a6184c62a8e211fa2328a5f8d0650c212eee304902320c618525efce3517bd381630a8e051c9616b41e38bbb1ce1381670286091c962fc430a80f10c262c5c1f78ef70c1e2a8430b8fd11f7d38167258bf1083618540788e051f092fc6725861501e22fc413d85ad078e2eec6854bf19c96184c5f8903e9c0b2bc480d4bf18c26392c30a80f100e205e46428ea517e2183c70286170486382c3048fd10c2616b41e385ed08c63a0c64f8591068a0d2c5848bc5153e1844240847d1f5e29a2702ce4b0bce0fe4752860f0c262fc42d683c70c2a03c40388179190a3a0c70585910c1238145e2830b1796184c6d580710412184c3088ea50c2a03c475184b91f1636da6d5cea50c1e1844226861501e236ac62d8525097e0cdc6978f8b1d45335666a8ffc96b72d6c3048af719aa3a5265fc61719e62ebc2688e1a9b6f183c6db8611089a177465f8ad3066212046da8ca49c97182c30a807114d541965c79064994740fc3054e958c121e4474a8ca29ce7184c13d80cf1ce6392a7d1c8011f452ece3078611089a14942f0847f15a535765788d5c96cf182c3048b6717663a4a7dfc6151f7e018c6654fbf82563572609ce531826362a697c60f1a5e3efa713cf451c4d39fe73f8dcf0c2939fe73f90230c113ca679486169cff185407c8e7e9e5317647944c558c2e17a462a4b9d973a397c7e58cdc998f184466386170bba2dfc64986130c12408c08e8eca9927184466386171e5a0fe43058c930c0e331c30b86111e5a12e42018af10bba3d6c2a88609205e299c30a8d970c0e3ee45a08b2f1ff22d347a18aa294cf331c30b86111e5a0fe4305860915e2118c2d685470626126c304854708c6179430a8d970c0e3e547dc8a67165e36b45a68f431ba1331e6cb8cc71b2e3d5c752903e9eaf3d5c6c4860a998f331c3095079897241e27abc609204618546cb80f102e62e2c60d4d89823a3bd430a4cdd99ba3622793c6151b2e411c5fa8f269b1335948028d891ead352e6a58d2d20e53cfe6348f3e9c4f346c7f18e26955318545548d969c5b411c03e8ec70c2e18546cb8db91e7e38b25bfc6170bca18547248b7e9747090c5d1829320f53bd6306817301e235e27abcf571dea2c7a52ccd970c2a0a0452c8d931bbe356a533c11d16821852765c6151d96365a58fcd91163e299a5ced01517392dfe6cb86150502185c07884b916fe33ca6facd690aa237d2649cc930c29389e7138b5c973b2e747118b32a03b40746e64e29987a373280ed01320392de65bc901c9a0f12e46838e2895732ae424d8abf15813e3e29f8f8e95df3fdc5778b0897cb18241ce8be497df2fbc4e38e569d872d347614b5d9e4a2d746cc8d39153a2c8266ec96719b92a767ab8d9115392dae5b58d6b123a35d2791c21f03023c8a5bccdf116f23ba2605c9db18152c7e4ec8b1e9b2327646054a57923a295a69cc9e11a71326e4f08c9a99bb33746c84b7f9ad2342a55ecabd0c293196632860c9ff30a4c7fc50918bca424279ec1df1e792d6e5ad86090f223a545bf5047949e411a6c3cd7f1b0d384e25b8e1299d7185c2e785e319d5374e30a82811ba63a8a634c60d00fa31a407e8b909a2b069c68a4bf581022fd262ac61707f231527a8c60d05022cbc7a88e9e9e3b13442648b4e9d9b183408e8ecd1e3a2cba6cbcd970c1a04ac7474e239c463ea2747c60d1b2e04747478d9715e23cb4305860d0c2a184c30b85e71aa617746cb8af11ce212e45f64e8f8c1a3a3c08e8d969d1f18343058e8f0c2618542d683c7177639c2747c60f1d1e354c30586170bd218347a7807d0c22365c5788d4d1fcf17a423185ad0aa20f1c5e28fe69e9f18346cb811d0c0e3d3c3054e8f8c1a365c08e860b0c1a3a3c6a98d9715e2183c3038c211bf63f043098c8b16562a343044dfb8c2e2b547cf4c218c1a365c095860b0c1a3a3c6a98d9715e23e7c6108d691bf6184a747c6150c1a3a3c7e08e8f01e230d46cb81370c1640fc3094f298c2e15447944c219aa63ecc3054e8f8c1a365c08e860b0c1a3a3c30980f11bf630842d783c717753a3e74786171aa6) (ReplayFast.packedGroup 6 0x2dd463a4c978c2a348c64b812b191204ac56a8616992f03c47aa4d239a46325c30a8f0d1cba297c6cb8a630c2238f472985e50aa2357c5788d1516ea18547b986091cba325c30a8f0d14be18446af8af11682063c2f28d9719922c947918a630aa20a040b9882510460fc408d83f51c7a394c7a886110426154481d8a6110462c5455383431dae2e340d38a8f0396349408181e31e7a3e647a68ceb0ba62cdc7548be70c453d467a8908c9a2b345472e8f0d14be357c57885e50c2a365c140817314c22c545c68e491a9134567a8908c9a472dd430b4f899f12348c23285951a29352658a8ed7034e182c7298a5b104618246a48f811e9a040c10981ca9abf298c2a885e51e1a397452f86151b2e181c0b988251046357c82f811d14ba32c45ba8ce91ef2132478e8dd9010a2a8c7a9505f8bca37a43048dd920be33a264bcc97023a182c1e38b750c2e17a45788f9b0c22011c83e855119e2085c54585ad15ea3a0a83ec61118c6185264bcb750c2e3e6c30880471c9605cc64b861320fa320410b8d27151629ba83ec61720fa132474c4a8b9a4e2a2c6a34d498c160f1c21a83411a913e6e308861518c6078c67380f11ea9339e0958ce70c2d318e0238e4b02e6184c63182c71f363e748134a6f94de3b5a673caf1023a339c6744c898c2e2bc408e8c8919cf17a43054b678992185a7d7c60d1d7f34645ba86169a33346430680f11d7e3eba68ccd970c1a3ee42d78f5d0c2615447528b111a3241ac6c4903f0c1541ae2f285510c0e18241b6854117ca4234183906b16ce2d3408e8b409e8318340b985e50aa203c435885d71cd62bc45a08f411af22d3430485411a32339c6fb4faf8c1a3d743098f490c22175c30585e91f5e35a41268baf00e235727d7c60d1eba184c7a486110bae1ac47ca860f0aa211fc7d74df79bee2d527a4c60d1eba184c07886b114aa293c5ba80711d7e085c76c8521171e35743058b4d0bd23d24305821714aa293c5c78071041a419470a8f7c9e933d246b48a831a8e2eba7a4d0890b5e18347ca860f01e23afc30585e91db22d340388d5d0a3214747a48e4117bd3d263068f491c96011c0bc8f5d0c2603c452a8a4f0c12018c5d88fa51c8e06543058217171e083457e8cb3207e02841228ea31ed22af478c82c3160e042409d4f5d847a39c2529ca4b14a63d72806d00d138e313c66e4f419e8230925efc60b09920d345ef4f2f9e1a297a5eec34317b92dd630a8b751e5d3aa60aa8ea90c153cbe7978b8b1b2d3cbe7d68614966b14cc59a4ebd8c2e175c75e8f2e9abf0b1c6af8b70955b2c4c3064dbd8c2206946de4ee59c96049c7724faf8c1e18540788e711f5e18442928aac9f37049c7cd4aad8c26183c2268aac94c7298c786cf0d198e1832786cf0d0c2a2e1c3048c550c2608dc7948f270c192e1e7868b870c2e181c62c8f430c2a365c79484630a8e3c745a781dd1cce3b343054f0d970e185c30a8d971e52118c7868c550c2609e43068bf5208e3194763860b1b7237845f14c55970e185c3038c591e863ca430a8d970aa23152786cb870c2e181c62c8f431b2e3ca423186090a8e183478e8e670c1604747864b878c0e31647a18f29170e365a62ccc590c1a3a946cb4c598c1a331c62c8f290c2a18346cb8bf5155238b455486171e7e0b1c6cb81ab0c2a424456e8d029553183479f861501e22aa279fc60d198e184c62c8f290c2a18346cb8f3f1e5218346cb861517ea316430985e108c6181c0959049057e2e1c0ef8b9f0c12020c6ab8df518be3ce46ea8ae120f2136c2808ad91d0e2d345a04f3f8c2e3cb41fc860b1e7e184c62c8f2d080a185c2a884b90bca181c19c8ecb08c6151c57085ad1a322ae48464f3f8c1201f479f4c5998b2365c752860c98ab411c78e8c6518aa182a62cc6111e5218543068d970b5a316484881ab058e33445e6861099a3185c56e8d031e4e33441858b3c9a07365c0d5861504f23b2c2d6821308c6181c304854706262f946814add9b2e185413c85ad08c62b7262cc6111e5218543068d970c2640fc305811d18b231a46114c598c0e3ca430686110c263b2c81f860b023a31642d68bcd0c2e17947888c950ef240745b090131d8a223480a8d871876218462789b9138e25644c289271b2e18243c785471c163e8c5f289151f523e4c5ce4bcd9e5218346cb8b8b170d33467948d97042618547ee81e3208e08fc6688bcc967b3b2c2d68f291b2e084c30a8fdd03c6411c231823f19a22cf45e68c2f1f0e3f5a681c49b1a0633fa794cf29198e1832794c4630c2a365c3038f291e860db41b983710c1a1824078905f1762185c3058fb31b823dfa794c4630c2a365c7948ecb0b5a3e3c29f84630c2a365c303860d01e2417c819860917ca2d3475c8e2f20d6121c7ca834918893ca630b860d01e205cc7948ecb1f1e2bc47bd8d79090e41cc3044f299e5237048458bf31ad218246958d890c152fce765860717e6352a765c6151b2e3b2c3068b8b1f592a8e2a48be49d97185c76586130aa218346cb86150c0e2a8c789860917de03c40b98ea51f723fe48118fa718362d34042906b186e078c0e78f52986f18340b98d970c2a0a0407886171d96184c2ec85510bca181c6798c37080e101463c8b09159e306473d8b1514b23b52789c60d151a331a551cecb0c2618347948af11546)))) (q (q (ReplayFast.packedGroup 6 0x2c6e014802b1b2d3f8e30889571fc62c6a802d0050c212dd65ba860c9afb26ec3098d7d1b3a36446614b1b996a2c6a802c95720093c6e3088c630c29401e52f89849f533ea457b888b2036401a562c0f115893fe65318ff91e5a2bc43068f1b174e118c30a8d970c0e2cbc5a08ef51e862d34304854715c23fb474383bf1d4a3aba743ca631ff218547968af11e1a3bd45a08b4d0c0e2cbc7a186090a8e3fb478d8463174e2b84306817301e2365c1408f331d0e3b4c58c844b1eb6182c6a18c6c9987330c6a78c9aa0bb018482e4f5d9eba18525abcb571516185a756c11d1d5929e60ba8a789e3305d478c4c6398c6298a7aacf550c262a14738860c9eab3d540ee861103ca3ccc5408b7f0c192a065428a8103ba18447aa90891d4e3bca7aac6091eaa3992769c609069a41d423185471da6341a661ccc316413d560f48e3e9d8f18347638f549c97392c7864b619e1a212c3bc8b611cc1330e6a78cc29feb12e430b4f5b9eb6185a6a1cd430c2d41d62f486169a0f341c30b4b5796ae185a757ceaf0c2d2f865f086169e3f154430b50018ab6185a802d0052001339e042860ca003259c65a90009a9f2dd43064dbd971e36f252fca5f0c1a418c0788b750c163d5430b85e91a9e148428d8ce71e3e39c43094d4f8c1a297c07880711a9e41d43068a5f01e22dd430b90630c1617a40388ff51db233a473585191a321844556804719822aaa83ac61304f641d46b14d4f8c1a2dd42648616998300a40ba82171e3202746608d4f0c114176079802920ba2aaa6a1c0d1019e350a6a7c06f005205fc0238d4f18a1297e52f8ff90c2e13248338f4b0c1639943044a5f9b2e0a0452f860d01e234227fccb750c19297e7868a5f0526365c531860d02e603c45ba86170aa213247fc906b1af235146738faf1c8941ae3068b750c2e1794531855101e205cc303860920d60db42a08b1117ca3fcc761908ca037406c6c58e9b0c1e40ec30884471f72403c0218b750c2e01c471e8e5302ea392c25c8b9b1896049c062813d028632045388b351865312e6258e532076184471e8b9b16ea185c25c901b1b163a6c30784470c2a03c47dc900f0086392c7b28c6b1866184c6408ee31d3a09ec09490751605312e81d861118962dd430b84b91f72406c80780431b1601c472588230412152483b8e3b1852182a83bc6110972033c83b8f5b0c2540ee30a80f11f72406c807804318962dd430b807120762094411811b1c7a05d4725821716463f9c57c8fb117fe188454482c31dfe3b9430585e920613f9e30a8fb918c6406c5ba861700e23a6c3078fe71f7218540388a6b0c15406e30a8fb901e2406c6258b750c2e3ee4038811d1c3604747dc80711aba03c458a86131a46320474d860f0c2211345644e1b9c36134471a4b159a462c5476b8fb9058e184430a80f11d3a09ec739811d0252391466681a31b0939ce7dc861501e2406a691cb151a4618543098fb902ea392c0788e9d1ce608f46668e4516b1348e30a8e9b0c1e348c308844d17ba3ee403880f11aba29ac564cb750c2e3ee403881750c1617a46428ac914f9348e5ee8b750c2e348c30a8cbf18962c8c0788fb9042e011c03888251046046c0ba8e4b023a371c7b5818f18ce040c67280971522304265fc60b197e16f471a4cbf9f7201c46ae8b750c2e17a465f4e3581e23ee40ba8c4b00e2182c6428b750c2e17a46ae8f6d0a9238d25eecb151dae2dd430b8fb900e205d42eb8b570c223b9410b8a8b171e00a404b8c4b18a203bc7dc80711eda2aac2a48315013e18245448bdc9897312c5ba86169897312c6b48d2314a618445ba86151f72318c02380f10bee17d40ba80712036148428c8ed9042e2ebc2e78ab51e922c4c74b80291a2e025c1d88cc0989718547dc8a530c22318c2a888230c2a03c462581051f72294c30880471a4618540788e5302ea392c52d8a51190216e42db8ee51ed604ec3058d19078e3e046308ede94a32dd47dc8071175d294e529861501e229447dc8e9d04f633346854a5396ea184c2a886130bae3ee40388baf8c2a3ee45358d5d0c1617a45d74a519f7229445294e9b8c2a3a6c6dd8c25149e292c7dc8d5d01e20a0472e8e53104a29ac7d68bfb0c16185c5a685e914ea2a646e985af15760f6c6544dbb81e23ee41408dbb1a463afc6304c259d3603c46918b75184a185c68c8e449d3703c47dc803105023a6c3098e531b7620944118e2502ea3f1c5ba80710c2e13445fe8fb900e2377418a8fb900e2387c2a48fc716ea185c26880f1050200c474d86131532357410c8175190a17a46798b5720863c6404f8e769bbb29ac3054bfd97fa2e3c3088b9b1bba33e469a4c259f7205d40388c249eb718442eb8f5a9f73365c7dc8d691f293ee630a8fb9023a2d045a68d891ca603c40b98825104638945318b750c2e179464b908d1872021460d4c398c0e18241ce83431871325e7528d969f73365c752860b1f72325c2f68e5d078e365c7868a5f1992394c41288231c4a298c3038e751e02320c0e98bd10c1617b430a8d971e1a397452f828102e62a343048eb51a912f463088bd1173612e42eb83351d1234c46804fb99a4620944118e5d1e1a297c64b8b750bda0f1c6cb86151992046c81d8a630c0e3ee475282971e8239d43088c831e463e2264bcb750c2d348e6918c9714c6) (ReplayFast.packedGroup 4 0x185274ccf0d0c1618443068e991eaa36f45cb8047042e3c647638b1b1c893b1e786860b0c1a18543088e9903c23d547634af19e1a2bc47634dbd9b7a3bd430a4dbd9e1a183430880470c2a05d46de8c7314be1852639c21720ba31ca6decf0d0c22183472281271b7a3c343068e450c22018c52a812715e2011c78686110342185410b8b8f150e2d5c7958d329b7b36f43094e3f9c7e2dd43084e3f9e1a183471f8b671d3129567868a4f14aa398a786c60d0c2a3c343048f4b1e5e3c34304807d045a298c30a8e4914be3cb460886109e1b3c343064b7596ea3fd25abcb7516ad3af65ba8ebca0eb2dd483a4ad796ea2b5c30b4f2d96ea3cb271fcb751c7d2f865ba8be096cf2dd45b34f1f96ea3c7a800cb7520013cce5ba8f3299e72dd46794f0d96ea3c345b08b7b1df22cec3058c3b1e1621844258d89100235c457b861502e63ab440887790c0e3ac480d878f1ade295c6cb8f2f197235dc6bf8f47200e3d744dc8ff912b2298c752900d111a2daa7aec6151eba365c13c8ff9188235cc83f4b7b869a151c5bd8ff90c22118c5d48ce71b2e084c7ee8e0899cf365c6738b4e96f72dd45b38e6496772cec3c78f0d10961de44008b7b1c1a40b442f4b3b96761824786884b0ef2404c706902d10bd2cee786884b0ef2181c75888011675)) (q (ReplayFast.packedGroup 3 0x3a04306860b0c263a9481f4ac58c1a3c340ba8ac49d033c347408b0b1d3239263068e491e5a3c3430686131c96318c4ab80f11b863b044dd8cb512ce212c4088e29122630f480d880116fa3eac69b8d8110be3834031860b02ea32147249007078e37a43c8904f19323d1468d8d651fc63c3430680630c1603c452f8fdb1eaa3d7a7f1c9270b5a3f8c82c8efb1f513f8e80389131fc63c9472f90070c1e32ac8028d7c9d833c340168ec09617293c5258af116163c3430680fd00c605d46428be096173c34305834b0c1a03f45278b0b14963a645788f331d3a184a799ce3f0c1641d47998ebd200233ca74cce9914be) (q (ReplayFast.packedGroup 2 0x182c1e384630b5a293c306861514be018c71f817520ea392407886111e3632145468bc51e3e2b5c8224e819e1a18547408a790c19293e786860d0c2a03f45278e9d0c25293e786861514be18340ba8a4f0c22011c10b905d1ed9293e527861514962bc47964a7981e229e252fca5f0c293a0630a8e81158a) (ReplayFast.packedGroup 0 0x3c3471f90630c2938fe71f860b1e9639943044f4b8c2a3d2c7868e810c1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000808000040090000000000004000000084004000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000808000040090000000000004000000084004000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000040090000000000004000000084004000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 74, 86, 91, 122, 172, 175, 186, 207, 215, 231, 234] 0x48000808000040090000000000004000000084004000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
