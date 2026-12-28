import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x121812))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x11218d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x6704e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc31833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10317b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c436851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239454869)) (.fork (leaf 0x15a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7)) (.fork (leaf 0x10e1a1) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433865) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1121ef)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1d632c5586b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e470881)) (.fork (leaf 0x14227448821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d85d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1181df)) (.fork (leaf 0x1ea1d439855) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11518f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466891)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10e1f5)) (.fork (leaf 0x1422744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1762d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108a0f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a473869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x111197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631461883)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10817b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21b43282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1141df)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11218f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c434831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219422825) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1161ef)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10613d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c437831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be17c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x107147) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xca18c22825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021f43a86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xbe16c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x13623c45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1da1b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1c61cc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39462865)) (.fork (leaf 0x10117b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1762d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x18622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0x121892))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11518d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xbe15c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1962ac45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39857) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1a433827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11018f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c436831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842c851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x87)) (.fork (leaf 0x1141a1) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0x120810))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3946686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x16a2744a815) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x104147) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c634c61883)) (.fork (leaf 0xea19431825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1622a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1942682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11718f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e234466851)) (.fork (leaf 0x107169) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da394628a5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1161ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a473867)) (.fork (leaf 0x2022043c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x18624c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1101ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3746d89b)) (.fork (leaf 0x10c16f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x1c22844e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x107607262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b454831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c631461883)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1111c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11318f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10218428821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b23542c855)) (.fork (leaf 0x1762d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe618c29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778ed)) (.fork (leaf 0x10e195) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac5282d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842f859) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c72869)) (.fork (leaf 0x15623c45883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10f18d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32462845)) (.fork (leaf 0xea19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc67eb83f0880b11442bf43ff9762161a1fdcb3d0d8a20b21f9cb410a620c6a1dfc3bf1fc10fc61df8fde87cb10945a043e39156230a1ecc887168504e659b879f02721e721e7c77f14a10f2e35b8674878f1b144b143c1967214c41b143bf9fb607047ee439d91f60e721d1caed16a50e8635f86e6873b23e40bf41fd83fa2ce21cdc80917ea20021ccc125028a06221cbcb35107e0e221cacb3d0efe20ba1c9c4a9174e12aa1c8c8fd02fd0e3e5a0831f174a0c6a18fc31f16810e362c18b46871721d44614389966a25e436286e6870f0b2c162817c86f72ce40c8852d047d0de60c884a286d3065c3a1877b0e790d9e1dc83b503050d961db85a907510d8e0fb8b3886bb2adc5a343518dd62cd21a6c98713162d4a19bc92b066d0cee1b1836502f90cde4978188866b1bbc59a4315827604f40c1431391c223940bf431186c20d7c0be430b8b321f8a184cb3508120234081430786aa0d4c0be4305864a0cac0c143039ffa4032124c2491c6d0bc61248e3485d3092471942e5849238c2168c2491c5d078e0f18d4a859b078c6a442c183c6351a15fc1e31a890af60f18d4283d307a469e42bb83d234ea15cc1e91a710ade0f48d36856b07a469a41ed83da347a159c1ed1a390ac60f68d1a855f07b468c42ad83da345a153c0db1a1d0a561178cb8851b08bc65b428b845e32d2143c22f19650a160f78c9684430884643428384423212111c22318f108ce1118c7683d731a411981eb18b509fe1198c5684fb2ccc44a427796661d7a138cb330c9d09be599864a84db2cbc31d426b965e18e2131cb2f0c6d097e5a0852b04a30a9418b424f832a19fc4758674849b3924725824b854e2d02124ce2b033238b211fc1f3167108ee0468086844b27244e5817e843f323c64881f18d162cea0f6cd13032e34520f4cd311a66064e59c81931689079e6908b8b1a45078e69f81a31a8107863638b3c824333fc67e8cd3170a3352088c11119d1036e06d8cf919d2074c06d8227045e33e40908ca91972332c06d822f03de33e40908cfb19c2338c6698cd5198e32dc11d8ca683a732f45c18cbe824333a464f8b7b1941036e11f80db045e32ec1138cad044a32741108c8d0242078c0f381e903da07840e9900b201230720e9c1d3185507860f08c3883db07c462141e983da31420f3c1e918c1078e0f18c708243087c63f40db845e089c0f782210446333c6688cbd197e32e46548cab193e32646438c79024207ac0f38c5918b6315462480db188d0486634812118c508fe117822703de33946738cd319aa08d46658cb9195608ee64b8c8f16ea324211accd519a632f45c08cbe846708cc622818f188d08ce0f38c48845f32bc0cf8cb0844f07bc1128c9a83df089c11781ef03d6079c6358c6d18ca316462d8c551892035c623422f844631ea113c221191108961128223043e31f2112c2211915088e639819d18e9088664081951905087e0f181ef18dd078e0f481e318bd07a60f681e9189d07b60f881ed188107c60f8821f2012401c60d421f83a630a20f8c1e1186d07be0f181eb18b9078e0f481e3189907a60f681e9187d07b60f681ef200e401460c41ef83a6309a0f6c1e1186907ae0f181e71895078e0f481e3187907a60f481eb200a400c60b41eb83a630920f4c1e11865079e0f18c3b03ce07a48008fff182507a60e98c2083cf078461741e383c6079c80190011829079e0e98c2283c730c40f0cb311859074e5968c1e838f00245e4800a838b00245e3800a838300245e2800a837f00245e1800a835300245dc800a834f00245cd800a834b00145b18006834700145b08006833f00145af8006833b00145ae8006833300045ad8002832f00045ac8002832b00045ab8002831f00045aa800283132ccc5978b4e83072cc45968b4c82ff2cbc5998b4a82fb2cb45988b4882f72c6c00541799632002a0bbcb03001505d654a800a82e32a4c005416f9522002a0b3c99d0015058e451800682bf227c003415d9136001a0acc899000d055e42e800a82a31dd4003414f8ee6001a0a5c76f000d05163b6800682731dac00341298ed2001a092c6b1000d047e3578006823b1ab4003411b8d4e001a08cc66d000d045e3358006822719a4003410f8cce001a07fc665000d03f6331800681e3198400340ef8cbe001a076c65d000d03a6310800281c7187c00140e18c3a000a06dc6190005035e30b80028183001c3078004817f001c3068004817b001c30580048177000c30480008173000c3038000816f000c3028000816b000c30180008167000c30080008163000c2ff8000815f10dc004409d8582001204cc2bf0009025e15e8004812b0aec0024093856e0012044c2b300090216158800481070abc002408184de000203fc26d000101f60d3800480f7068c0024077833e001203ac19d000901ce0b1800080e30574000406d82b20002033c0bf0009014e05d800480a302dc002404f816a001201bc0b1000900d605780048067020c000403181020002016c07f000100ae03d8000805301dc002402780ea0012012c0710009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17962f28faf093e3e922f2c1bf1f7117862f084a71e6517862128f408bbf177c2538f308bbf109479f45dd8bba129c79645dd884a3cea259c4b30bba093472a45dd8962398a259c4ab1ce1122624484b3049a394a259c4b11cc112262558e6e85e30bc4244824d1ca112262588e5e85e312ac73642e985d20bc41268e4e85e312c472e42e9895639aa124c24905d2137c70d42e9834e38a2172c2f105ca137c70c42e5834e389a15cc2e90572137c70b42b9834e389215bc2e5056e137c70a42b7834e388a157c2870582074c69482b8850f125c6aa428384660afc15b827f855e349a119c4971aa5087e1438489043e0a0c119827f0965176e3a88b3a8b9f18c40248b3488af115c5a245cd93761d1c3df857c88cb1a7c056869708c9134e5a285b109a5121e0cc84868b97065406280a5010d172626b8b3c8b8f0eac5d383ac8b8b1b4c3dc824e8b870ebc5bc83a88b83257c5ef89648187067c061457f8afe2d1a2c4c589168d128e2518b448b6f1f9c59d45af8fca2cea2d4c7a3166d169e0cc886c8b4b278c5a141c5838a17c2083c1071669167e3738b348b3b1ba459a459b905a2cf22ccc8291679165e0cf86b484ef064c13b4275833209d22cac8cb167d16464648b3e8873065c0b541a9835210e22c6c195010d04060808b348217042c59a458582062cd22c1c105166904260848b348b03063c01741f983f22ce2252c4a5168912b62568b44895312a45a241f583ea2ce20efc1df166d07660ec8b3680f3067403c41db83b62cda0eec1dd166d15f60cb873c86330c645a0457993ca2d0a2bbc9e7168515be3cd8b368adb1e8459b456b8f3a2cda2b2c9e91685155e4618b3e8aab0714587454d918e2cfa2a5c3211681151e18b8b408a8b2ac45a34543905e2cf229dc7e3167514de4ef8b428a4f2ae45a34525956a2d1a283cab3168d13062c08b468977065433a42b190562cf2145c8271679088e0e385f6809712ec2608b508093012c0248b3f0c6a2cda0e9c2b103a6341c67f8cfd0516074c683812119fa33fc684871919d233b466c8223197a078465f428b82862cd20e9c507051633a40e985270a0e14941118cdb19820a1c244821f050608cc259827f18a62da462a45278a0e2cd466a8cd90a4a088a0e9ccd319b2074c1114525997a032c65f44419dda1104777444d967a20fc226451d85b20b7c0be451b968a16ec5a281910509146606980d102f9145e59c81b9031608fa28ac95d17fa258a289c93b127e2d4a285ca5117fe292a259c4b318cd0a2e1458cf0893b12747e84509893a3f3a283c28b19e5087e10f8c92891312246514505918a2cfa280cb3b10221f9a27bce9f065a3a82279cdd3102a3752214c25d08521c3409744f192f211244af88ad02fd13a645a82db12bd137e708825d1c1d136e6f08dd31732375217cc2f9167d136659a810316fe040226bc6d1104d135641b882889a70a9425641fb83f62ce2268c25d167214e4030823e899f063459c44cd966a042c5b38106899714c40d884fe897f1dec3c1817e896f2c2431e425d84ba2ce218ecb3f01fe045c46042a7863a2d02146c7850f0e05fa142c53908f908d60c78624845f2cec3f58be50fcd089e47588e702fd07be0988b79026d07b61db83b316a107a674f833d1d4104464b08c0112b9036e25b84b903c607a406ac2211a5e07b4146828501b607bc113822f1a1e33f46888cbd046a044465f8cbd19fe33f46478c9101aa1b6459a4111992e32ac0888cbd19fa043464f41119972329c65b8ccd19c2044467a4285850a331c153812119b90a361538121051a338467b80db1a2112e624b8d58896f35b46b584b703cf356c0f38d5c896f088469582bb096b0b34159c4971aad088615984b5051633dc110828d19c512d6686828b19e233a46858cff170e33f2145c22119be337411a822383d6330a110c1eb050a33220f5c28b096a12dc1108223096607aa25bc21f192912d62448ca489672d0459c8c6500c6318a0d3ce1d034e387a258ce57034a3962255ce65116a399a253cf2707ca3ca224fc49f16863e8c5398fa0893f2cfc24f8b431f4229d47d1449f966e3e842908fa2893b2d0c7e684731f9512667f681c51fdd0a567fa81c71fed0a361428ccd052a12241138ca8850b0a3424c821f050912662448ca6843f323c648821f01222cd224bcd4d167a1e246a7449596762b0c249c74d0fc5124659c852d091a0d9c247c187040207ea246cb39040a122e02a83628913327c0568ca083ef2cfc45689790c4e230a0f9cb3903e601d40fb4487853e0b6413a44858fd22cea241cf7f097e3e02240cb4313ca2fe44f3447f8b0a2d1a23ec2a5094511ee4d989b502fd11e63cf8b3688ef017418b44758f022cf2239cad5167511c63768b3488df118422f817c88db14142878b5088d7234c46e818888d327845a14467895a2e3c2534465826e06240d2831488c723fc369895c889f2ce45a083f30a620f0418b81f3010a01d40c1439191fe0e42226cb3d0ef21f34414444b914e05fa224c8fd114e257a223c6bf11fe257a222cb3d10a61f1c4164443907e20a2220c939126a062221fc8a91392293221ecb8d03f110ee45488c2886f0c6c5a044359b12367a1d1cae1074510ce59c81fd171e0d8a0dfcfb5037e3eda217ceed07763bba216cec31da9109679a81a91e6d) (ReplayFast.packedGroup 6 0x36e31986410ece35bc3a887bf01b51d9e31a80da8ea31d8c6ad47359e8611747a246339a422d0c2ed8d2286072d1439a8b38843f18cc10f85cf060518ce59b8751043e1d9c59a863306051d4659f8303009a087a39dc73b0ea22cfa3a7cf191e2e1d3c2058b348f833fac14a47bf855e0aea3d4c6cd0d3212ea3d3c52b09fd0e3e235838e8f472d14152852b09450a161428b448f4328c451781888f3f1a9c1fc85c08f3b0f944c683ae8a7b14f42968a528f370a741da85c28f2b33fc0a18cfc8f2321dc234478d854a10641d7478b80ba00e23c4c9b1157500e601c858083e307c434483828f072f3c2ce47818ef62f3c37ccb3b101e1be23bdcb3b101e1d2c242477594e62d0a0afc50502be155a0a2c53b028a16da3b9c2a104e9102e4c2840b167d1c7601e85808e371c7438d8b528ee3064c0fc47399d7e3b4c77287388edf062443e85948e7f1cfc2ca476d8666060a3b5cd710bf518f67668ee11ded0a0e31e812105051da604786b28ecf0c0c024821e8ecb3dfc5188f808ec7360c1048d8487933bb41e48eee8e932cdc3a487a70ad91d866d68db48ebf299c526475590ea169a3a9c2dd05ae05f23a8ce3907b238ea3a7cf17081e3c6239cc6670d4a19a4787866b094e1ce239fcbcd0b211cee71c82891c751b9602f86e4821f15ac087856c8e7319bc7a787311ec23ddc7c543d187a2060a39acfab0a7a3eb2398c61f0c3a0efc310863907e218ea396c81103111cae343890c8c5b2cd459f862b0a0a047c08b8bcf08e111e633d84ba829711a40a58564823318b4282811908f11ca60a88129100d1c9e59f8a5f0e4b220c2ab81130b29047e08b81130b39033e29d811f0909033606680cf02f91c862d885bd0a890e6e25183a5032602b41cd471f85162fa42cd470b8c4e08d2380c41b01920fb237fc77d0ef205fa22ec9cd168e11745a246fb831a10e20b1c57702c611a237cc74b0b5d1bce43b85a68ddf20dc3bf88308417082c1088366888706c459b84750885115e22b845116862b0c28346ed83e22cd221ecb39087a0d8a375c77f14c22952374c25304b22d42373c27b04e91b9601c80cf035e160236fc85310611b7642888330b351b66100820506cd1b1e0d9828a8d6f091c2cd46b588b611640be46b3840208140c1446788ce2d12358c47316851abe01d81bb0b010b8e36584ba85c30b84171817c8d5b26e44dd817e8d4f102c4bd8b3e8d4b10bc77d46a3966a042c5b985828d433d647ba46919eb23dba2eecf491e3a177230bcef31e0d18467648ee28c1f3b2476e460d9d4a3aea168c2d11d1d182e73c8e8e89bf39e474a44b189be12c2304cdd91bdd181e6ec8df48be717cc6e146059b62370a301cdb11b9117c62f88d9e856b0ad46bd46019ac235ea2ffc2b51ae917ee6b08d748bc317847c286171ed917862f086171ee117862f085fb0c223d2a2f0c5e11eb517ee2fd85dd0c1e3c7a2fdc5fb0c1a3c222fdc5f90c163bd22fcc5f90c123b7a2fcc5f90c0e3b2a2fcc4ab0c0a3af2255c4ab0c063a9a255c2d10c023a42168c4ab0bf20ba41688e40895712ac73d45f98bee0adc2ff8e068bef17dc2fd8df08bef17d42fc8dda8beb17cc2fb8dc48be717cc2fa8db28be717c42f98da08be317ac2f88d8a8bd70ad42f58d7684770654009830704750ad624e82b51ac5135659e81b1037a135459b402f801e00340c7805d070e00ba347c3e513251a3647d867b032a1f0434d83ca8cb3265c32c46579516195a345caff112d1a1657f87608d032c2c54346539616194a33bcb09146919d658487308c7b07ac31e428383d633b414185e9893e341224ec1eb0bd2126624c8cee837f06fc24e4625837e189230fc61f0c4919ce7be8f908ce33df47c7466f9ef63e3a336cf511ecd19ae7a88f648cd33c4c2ef46679dd63c02332ceeb1dfd198e7748efe8cc33b0c76b465f9d363ac232ece9d1d61196e74e8eb28c9f12cc74242499bf60922326cdfd0491192e6e88de48c8b373c6f246439ba2379a06dc0db1b2d190606d8d948c7b33b42f441eb8c7a07ac662463d9982336a14acfe5052918ee7f182948c733f8c7f442bb857635fa31ac2bb1af9036e15d80db1b010abe1578d64857718d415982cd057618de0e982211a5918d61578d688c630abc6b342959fce0a521dfcfd9077d12767e4849c8c4b3f1c24e45099f8a1422310cfc30a1106fe7cf81be8c3f3e740df45e79f36179a30ecf990bcd18667cb85e48c2f3d5c2f0c6111e8d177e79285e0894f3c8c2ef44259e4210942538f2e884b109479e46118c1e184478d84a71e5518462128f388c1f3c14306cef10c173b6c304cec70c0f3ae4302cea30c073a34300c4ab1ced12ce72384b28913391424442f19c860bc2258ce3f05d112ae168824d895612c471e824d1c9912c62588e5a895712ac73442499c1a0922172ce0b05c90ae670482b889bf381415b42d18bfe069e16881a71c06137c70941a7834e38822ffcded0bf7375c2fccdc10bef36bc2facd9d0be7361c2f8cd730bd70ad46af45e99a060a0a15ac49f092e0af415a82ad9a4a34041564497892e354224fcceb0933330466b421f98aa087a181cc53043d0a56181829509323fca14ac2951ff50c0e181849f09323fc224fc2951ff106fe0df8fb3093e3ea20dfc1bf1f79179e2f38fb1093e3e9a2f3c1bf1f75))) (q (ReplayFast.packedGroup 6 0x2d0429c8a3b80c2151a51cc789168528d651a857c946f1b4c146437986f22d1251ac19316722d1429c84a286f314e41bc4a318a422d0c5308b36945f204c4014a299c02091c6ff42bb857624766b88d788f173adc1a58eb48e171e2c5a046bf8d821c2a127c6bf049d1b9e1fc891c813b020c0448382812b027404a8382852f0a5c13a45b3966e20dc4424379968a16cc1bc41b7836e1b9a513c94500191b3e5a185a517ee15da365c6cb0d9e05fa512cb4100c210742a34a23840e080c5a84a218cfa12ea504cd5d13f6277e59b8d8d1b1e1d8c6b785fa828b05140c449119222277a503cf8710b9215e4748856841b0834109836690af2b0442b464b90a60a2a321c64b0c86374c6ea8dcb173236fa502cb43158611a2501cb3b1586033a488c59d023a167a42bcb470a0e2fd4293484d81961662417c669105d211e2ef882e85e3177c42342b985720bc231ac6351b210aee15d8d92905f20bc42b4849905e3d8a3dec7bd09673bcc786448989121cec2598e8690871224741481f89123a023dec4251085129e78884a68f17150459c42478f162cec426824716691e2e59b884916751e063de877f106e1b7a227c911089d1dce05c89a48dcf031c3c546dd8372207a357c7811675131636e8b3c85c71ee433f82e284770b54357400d801a08ea22cc2d90ee500e602d8038858b11641624453859e114c37344839efe3e0424184c48df7115437d481d903a2ce2500c71f167927fe3db87430ef215f24fdc6310c010fb63d883ec93ef22cc458817e93eb220c52f855693df2b1429249ed95e614924f5c45308aa05f24f4c7bb0a0d279e4418ad3121927962288b4493c7220c59f477388a61dca4f0cf0f094d277e0af818893bb1d1c2be49318f6624c21f6c67f09a1078620e83ec8197032c0f08b3493b704cc5b6813493b319a442349d791562cfa01cc0c7035e00e2031c063167127467a986a11f1a217c1df87c107e2188442e8f891ed61a424e7c843139b3c2c212499994563e02431c9990851053e0a7818890173d4c7ae8f790ce6218c1df87c107e21884405885a936f2b342aa49af85622fcc2cc49a588f6267643c85a690cf185c433499b967a22c445988ad02fe1f0c2cc48ad91620a32225c8ad089526660308b38932f25540bf88b112b9264e3d8869d08f1261635f867b0f6213424bfc827166925ee04b8182919336fc2798dc71bb91fee59b862f0ff521fe59a8cd510fd123e2478b388d931b24464496392de2cfa4acc96517b625724aac8f311ee05fa268c8f70d3a12ea1a9c4cf09a10b161a9827b058a1dca26dcde309b636fc6e3495396820a9c5d184368fd323a43f444c5898a2d424a7cb3512f218bc2ce494d804a009c080494b917a258a4a3c0a70b19251606280c702f9250e4178f6092830a942e1493f907629bc2aa48bd92be0f9445e44c7898e2d1249ec6d50da605fa49dc12d16fe04ba37dc1b90df524e6353896f070124d659e86d5121124c65798aba87530eac5d183a887b30a241ec8b3e917b22d448842858ae215d445e85710ace0a12495c38516e60dfa142cb3900da0a145a048bd917a10e448fc1b91671242605a80b112122cf21f9c06107e52476353895e92372ce448bc8c712232d0459c80590a6210dc01483c0921f20e4344859e8ddb0244376490b8f4206740c148bd917a2ce2484c8370dfe1662483c18d0945238e5618aba91bb1b1436b88b71185234e59c81f916da07ea465c6c5119325e44af48c780c2113a462c8a70de5230e59a804108120422460cb3d04ba1f1c38f4791968605fc3568790917b06345a248bb91422cea45cc257047d0e5e59a862f072d22de362813d1669228e1fd825d06c522863dd8494913f04c401b812c9137176c5a148998daa0e4244bc13b014204ca44ac58500a2160a449c423111f02ac1d2488d92f22582444c13f02822d42373c34505461b9a443c09d0305221659b874d14c215aa031c063168121fe3ca849c90f71a9c1f283d512c921c659c8187040207e2398c3031ef219cc40587308e730c0c3a787351d5e3b047548738855f18cc6b88b39166e35743b182af10df35e46c6486d86061cc2334c74f0cd1219e39a85dd8e9e1772212c74f084918c6319863089631cec25842f18e760bc2244c73b0911193e39d864e8c6b18cc31a48658c660aba15ac21f0c660ad215dc63305750b4610f86330e760b422f9c633043e17ca2fac633043e17d22fcc21f0e7618cc2fc44ab843e18cc39d84ab1d7517fe10f86330bfd17de319821f0bed17ae319821f0bd51276319821f09390a0e319821f0505218e181861e90c30c0c0df485f8606189242ec3030bcd216e181861c90af1cd433648478e6a19aa253c74f094d177e3a78f150bbd210e39a8f4c905f1cd47a7482d8d7a1b040bf482b8d7a1b04112482996761eb4408822e904f04245b28106903f14b40c6823e903b07d45c981fc9037291c2cc4819968e1f1c57985448e3333fc38c8cfc902f3b14217863c90173e347b58f728ff721142b547f99efe3e045158a2d069917c610f86331ae217c23f9c3050536152a3f5c8ad0fd325bc4af47e7832207ea3f2c4f71d2639cc73e47df9d523aac27b8e730c151f5e1df862107e21f023e5c80117da1ffa3dac7b5167513262648b448f7f0f942a3476794be294a320c8371675) (q (ReplayFast.packedGroup 6 0x2f762cc8bdd0a85300e41c8c018d8a16625ffcddd05c92ff6141849d17f333a45d18cd495a32b442e34bf590da09c25f5c04707fa160a2f5cb3519aa17aa5f4cb3b0be62f7e27985ce93c7278c2ab4bdb83d2067c52d4b7596823a2c27b8b7497b32da47c54bd78d2a20225ccc6d117311d5e1788ee10cde1d5a5eac0c903c12f4e4218e968b9708742e541c5848a0712497c46f00751cae497872a97a32f544044bcf8e8e11a25e6c6030e611be63bd86f9048e1bb426c4bbb818a2eea57bcaf70c750ae65a08e8b09ee0ae2464c8c916ad2f265df84c0978f222c0c44bc5850617ea5bccead175d2a761ac8bc48eaf178477b8b791f151d064da87c30e821d5c54e4a738f5a29ca5e2c5b10afd2f0e7a98690977b39cc3054bbb814e04d2305c4df17123a2c30547c58d7a1f125dccf7f12163e025dbcaf30f112ed6162830902f9289e42487388ed310243b449078026003c483464d8026005451344898c9a1222124c2490911193e326864e961709243274af7961618e2330caf70cc12ec657b8ed2975f2bdc76846358c6a2c0a15dc2bb16050b966fc82e4974f363c57c45bd8b7a2d125c0cb8116792dfe5bf8b3c89af135c59e4b6796ce2cf2361c6c316692e9605a877290af215c5a34ba38d722cf25b1c8eb16c500be063802e863b0c7459a411781fe045a1c9c39316891b7636e8b3884fb092c13e426f80c609ba323c0631666191a5d0c03f027a081402a8078965f22245978b50973f0c540984b9b835e06b40be46079bba181a487c90f16692e664c68b1a961f2c3c3014b9392de22ac4b24b8d95360d9a5c5c1dd16ca076a157c2af15f128265048af897133aac58246b98d722e1e4298b66970b09742a1473189e63772255cb391ae21d8c255429d853a170a31ecefb1d26278475488470c7a1cc25aac2a516a92e0e45589b10ecd0d86211836097031eb4325c6cb0c952dfe3628b668d331a6417147558f0a0a344548754928f02344a34b7d83be226c234463d960a18f44e74b7b805a161226bc85309ad2d261018b4884e3018c1384b799eee129c4a14b5f9aba2cdc59c8d710ec62d7a5bace9316c12dce4b788ab12bd2db66fb82e496d33dfc2638f8096cf1eb441c859a96b3363457c436186c22d625b1c67f16b52d867548b0496bf17ec5874b5d8092011c2ab4b5b8f621ea25acc0a707492c265878db68c0b2c3c30247df8a122c22199ce9f06663a8239ac7df160919765a08299064a0c7a15cced91b961d846fb82e5103e371c6ee865d1d2e37cc75682b915ee39f43308e930e692d5e6f982b8910f0ebc027888696ab013c18245f78bee12c25a7c0d1014e04b25a6c62b0a092d2e7bf8adf1f012d2612181d893b702844ed423b80b6031c11d4b2f84aa04c2436c6530c7d00ee436817c805f00ec0174b1b92de22ac4b34b1985a212ac58bc60d162713dc7394b118c161832566c8ab14a9124e59d8ad30925281e59e877f0f76166209ccb370c5e299c09c47c58f8a281a535cb3d0efe1662503c69d14412746337894313a11f7e7458b411cfe3a4c3ef49d19eee3d747c58f73140e2b82361c6c30c4e167a436c311090d202e3108b088e632b34424873114d51d3e56689d08e732b3440547358f162b3439c45f18c122ac42f845e1959a21b2181c78b0c122ac451483030c661cd43a7873b043e178430c460d8f161832330c78b0cc110b63c5842c856b2ac415a42d19562182416845f3956218242f945f5956218242fa45f98f1618245588a290bf117fe55885fe8bef2ac430485f685072ac41414b0f8c1210d206dc60901b62c366d38dbc96172b341df4b09959a0fc2582c78b1d7d2c0e3048da495f318246d14af78f163b02396c80f0e592bae4b986c512bd12ae304878b15623a2c2554ae1959a217c3eb4adf898e067c3d04adb94c21dfc5264ad994620762303c607057127a65a38ac313d12b5e52f89b114992b5642987ad0ddd2b46033802712f501ee03e807b03bd27be5a388e913dd2b365a28fd30b7a3f5226dcdcd09b50fce1f98b40841b082c10681ec863b0d445e58334822f2cfc18e811717fe1642565c1b3167118266cc87b51b35173e30484b0809b173c0268b3695730eb45be83ae8bd72ac467487950bd521fe5a0842300c221fa55ac17f12aa169a43fcb410a620b242a3449d9562127443f4ab1997a032c65f4aa992de2a9611385c09547207c74b48a9915222bc0bf4aa18f6e1ee40bf449d893a0a0c38cc71919d1241e5a286b5054a241a54ec7850af92a6e59a813d14f52a660138a7a91270a942dd8892952f0ee405085c6952b0ae46ee8df295270d140be4a8f868e2a3a548c3a5175e0e9a547c3670f360eac0508182828b14040a2405386fa014c1c242b994520ae2258ca2909610b9651482e48c9b28a4326424994520922168ca2905a112ae51484aa9517060c1b38281070528c63ba8a31167d1da61c2838105021da2544c58f0b26288a543cb45054a134c03b84a2838b164c0e24a7b966a00fc3514a79832212ba027c3af009e0e9253bc5b10b7a0d72539c6b9107220c2537c9b513b91d866f084db09e61d82263c4c70992060a535cf531eb9242e264890a829f043c0a7856c83d33a7c75081e90ed916a62d48bcd0ad9242e263890a94d301dc2564a659682152c5b782a694b73a7c2358ea0948b) (ReplayFast.packedGroup 6 0xa142218b3f089e08ec278819502fa114c5a244f1929613344a58aad18e62cdc49a8b3a899b1ab45a1444f966a31cc59b894b155a113659e883f14d5110e6408c73166e17642218195089e113422185750101113659a844d09e1113e2218575167a1b140408b3488870a146398b37167a24c42ec855f0ae631cc6408c85127213345568b43167a2cdc38689bb137224f45a288c10886113c26a8b3a889f14b45a0851d147630641508c6888872cdc460870d167a2cd44bc8443122e02842274c8598e62cdc6428c8b13963212645c4cd0e8a2d0a642cb3d0bb232041f28515127a252c641c9b9168531a64a2817d00b62e7a4a5c4cd127331cc59b8b430e9a2cea266c4cd167a31cc59b8b3b0dda31a45a144cd98e62cdc59e8641099a2d0a498c397168113362668b35167a24c462d8b3b0f762054561848492632cf46398b37190a1de43be847519062cfc5388b39190215cc2af85670bb217442ea8b3b1586321c4988b450a5a1e6c64488c1086607cc10681831272252a644c6d30f211c3659e86d10a2a1c345004c8780c22d02642cb3d129e150c59e85990da6320c59f8c73166e29c42b5862919022cec56188e30fee27fc3c84c83899a2cd42ba8081050a2d14229817d04762ce2471c7bb11c5133659e84cd129f1eec59d44cd98e62cdc59e877f0999245e59c86c5078e257c1f28b41116a245a227cb4100c22cf4096893b025e032c59a883f12f2110c4a784e90292113a640cb3d18e62a7e59b88fd11fe1bfc54f8aaf15562cec49a88370722150c63fc74313fe31f63f8848498e731cc59d4c19983224ac04b808914c9113e2cd825d089d31ee59c81b10a5a1e6c2468c7898e731cc5a04c7996721acc0c1818711a531de59a82010d660c5463ac08f12fd31ce59c8c7318d91ca628e872898e700ec2b9857501020a14638c51d007131b659e87bb0ae6159c2ec8b35180631b4637c8fd11fe0a320fbc1f7140a1d1c1c84c6d967a1eec41c83fb04ba2ce40d88c0318da25e459f82c916862924561878912b20f940308af318ba113a636cb3d0f76300c3628a4912bd31ae56186ad157531a63dd88370929251e046897e8c9b02340be4081814e193201cc9450072251c0be403b9782020401d449184ba1242633c25d0d6d00ee00b8011002a00ec5a04081810201fc59c8b410a6228ee5a084231475319659e87bb1072228a631cb3d1066213c2cd4a2b967206c4298885e895b28ac5a2852b0959145e59c853100c2145a431c8630b3531865d4831887c72cfc52f83e2806f019c01b83aa954b27dc5524c1d8c622ce46b88d791839317e6da8dcd0ec12236455888c98bb007c00c80a106ce0eaa1a2c2470f6a1662151c3450546170a62dc3b9014204ec0614c5982fa146402e889e98af106462ac2a5009d2d265a48b3695c33e2c42dc85b15c1314e14689ae989f0fe45ea4c3594c229324edc13b13b52e2e5c58b36978733a43ca85fe975b2d0418c8bad063d2b565a383910a0d26de3d68ad50d8e2cda381c0ad0e0604b24b1c7c70a89217e102805908791d3e7af874e901725c44db476d91522e940bf44819ed63d7c7b98f8d10be2bdc405885d17863e221cbc48105922cec16d8b3f072e22d44b78c530b82257c16c883712c6032c3d68c4f10ea1cfc3bf87ad00c20f942988c01186a225c09d811503e62e7c3b682990631314e24088eb11ce1bfc59d88370f5a26bc627c4230da2018436980cb0dfe24f444b8197189d31462d882a506c21472627c0a70a39313609d83150eda0a6c18c425f8846097a625cb4715821ab4283476d867a1db2624c96f08961702619c24718011d263a48362980301845c281308dbf10dc042c0850a8d133641f8c0088871b14221449384ba30ca240c77f09022cec3d68b43167620dc249867f126a11ea240cb4314c22cec3d68b4316762b4c3a6846911062cfc0b184811892018441b86df0a62124c0678689029e2cd42888047109a0be42a1832504ba1332624cb3b188f1b4456a433b87fa0cec5ea46dd8dba2512622c25b0445310e14d8325064531060d886b303fd1ca60db817c82a305445e88728987f19fc2494c3d906e1d342b6411982322cfa28bc2570a2d258e45a82c912c62592392c725167d30ee0a7857694f316ec1528a789873016419c832293db2d1c3e389ec986f016421b4897970a04b236fc77f167620dc44b808105922cfc1cb87ad0a621b7c0308423186a108c3d688370b32150c065825d18362e7a61ac54300fa097460ac0a712751b7e3d686d10dbd225e3bf8b3b0f5a30d42118061167620dc2988c030a86213459a825d112e24ec0538c14986b2cec41b87ad0efe2f721bdc25706f50fb636983ec899b06c424681f306c60c540c181cd026e00d42664c17931a1b4428a4397966a1a241cb407d8376305a03bc07700fa234a39fc73f167d30ce0c9823e986320dc2a14c1d983a30be3a88b58950f2d142d88a86982b30540dc844e895f16840c384c3095d30b60a081a89857061c614c20f103926664cc8f7e984f27dc4b34c258b5a2d42611cb450b621e8a610c8371542166260fc511099530764fd876b8ed62e9a5cfc1f3173d241e5a285b1120d306e041809306313066041809314c9305660a8546982f06e40be4c1580fe05f40dd844e98271eec41b8bdc979b36ac6da8bcd1675)))) (q (q (ReplayFast.packedGroup 6 0x281c59e4c1f983e2cf221dc43b167d33be6778b3899cf339c59a46bf816a1afa25fc0b7097d30764c6895512cd2ff64aa8c168c6b37a46b886351b7e341c5fe8249183a1d82231c8ab08c532de4558cb69a1f0b1c128499391f6264a686cb6d04911d863b08b6c9a1736fc27989109a130e7440c47619b76372c3b042b599d21e5415a4d079b7e036c682c6450c8613cc6d68db89a03028401b812e99b725e43628c04940f20dc50345a98b522cda60ccb3904ba064c60c4cbb99b62d02215c25b085632ea67dc25b0b5a175c1114ca999520c5267cc0231951307e3bf8c1e93cb2ce429c819106f2095c0308aac90af11744f2885699ef3b6440b447d8b6211f245ccec50b17184464940cd966a03344a3444f93662cec23d8aa1089d0a16671828508a2162a29ac42b0a6a088a1bccb3900c214e445c42a1968a0a841bc4cf5995e2ce2679cac3179133c603083c099df06c4011801f003614b463c4c2393ca308a487cb350d8a243a675cb3d129627fc44c47a3968a27ac3d14ce78f0611c2519cb37016a02c453886291919242e1b3818302ef29ec1d740c1818202f405f817702de242c5194ce5955a08fa589ce8b1682196c32f8b13103d32a600e829919512b864a18ae084a32d0420c825093eb27d459f4cc19682107466042d996820a7c16c85468877297c43b843a99c711fc5e0838c99c325e422345f59b5617d266fc67b0519196e32d8e8b1d2d333e3a98c74951f16c45474a09999e33a41418a0899bb36ac62f4cdb80c214c42a34ccf99b6335424e8a0994122d7c6674cdb96762cf44298b7e99b312742fd4cd7832232f21e6c08f079a100c1c148b99672064445c4cd19bd22db25f2cbe51685333e5e68de916ad3336056869d08462a4253dc2991681241e0f683670486055453d488b968a14e44834119967e22ac59b8b3f14ce0462439c88b10e62ad2488cdcb1bc104e623d8c3482332cd459f89790c5e04e408c89108e831d040c44ccb88260ecc55c4cc98d121bc2663c063116a331615284190a72151a1e7ca61079d2b3652f8acc880b10145a34cc3968e16c41ff414f96862cec5618b3714c2325441b814e99832d041508a44997b32f459c4bcb90fa2f2a414c839105132fe59c80611672063465ec539047d30de59d87bb09091c365a083050a7230dc38646c991561b2265dc53f044532e6329826e97cb15945f28578980b2584602895e994332845a3438b93020e2a364c97901961b246028960996f0e4446546c991561b220aecb39040a057265ac62713e9113e59d8837089d32ce4f089cf144f211c5134a69811e29a2658c8ab15ad32be45a8c98929723f447f8b3d0dfe252a656cac3168532ae6d58b3b0c062ff45af4ae19eee19c4570437b967206ec02d837a99530d1c1b383b0880b16c4202491b92362d02618c7ad1861329e23d86ea994326c46504441888206741e84b9391be2e4a3d3c51105921e9a652c5b1068e1e6a651c3470a0d328656185ca993f0fe46124c9d80aa07ba414cb3b0d0620a264dc51d0995312e5a388e9189532665a08423054a291264bcb3f12de278a64acb430e9a29840b147f38dda1612386c7f30305053e48b874d029e1c32457c397081a2cda2f0c8af031113367668ee70cce276433784cd0bc1324e2178ef6992309741584bc9968e2f2423f4c8f854a108c1d84a398d6228e206fc0d901be0df2646cb370dfe15aa645c22509e131d61a78c4e984b2cd418a8c7503051f9e59c852d0fcd2f2e59f8bcb0b29168e2d18c24990b16642cd8b3904ba018411f847503662cda634c945180e2cd231ac6351b060aec4328b959aba356c5ca8d8484c72cfc026826284d72cd4024826a84db2cd4024826c83ef07dc5a14c4d989a2d025a6cb4d167d26de42989b686770b1c19d46f98d5e1be23e4c7c918d1314e6298b3c8233046459b4bb791ea2eda25fc0bb097d1afe05886be9177190445d470d8e1a2d0a1bdc37b1671054642f8b38825304a40a84a798a7229e212fc25f1681307e6098b3c97d72fac59a4c0798062cf2206c2c9183d071620681c4953b2a745a34a7390a629ca541c70b15050ffe5a383ff0afd172e5a3835d180e141a158c2b116790d561aa85ca98b7023c62d4bd197a2201a381c25d0e0532064d78b3c8dcb0b7437241b785be06da3e2c8e50f890f461e88eec98fb1e1c59d828d154219ec1854c59936227a24b1c963168d308659e877f1841275e5a088b5183e275a3fdc41d18b112fe59b84bf14ce1fea1e8ceef07920f42639c7bb15860d72457c8af167531a659d8ac30b9a1d1c63e415d80b20d8a0acc15902ba15323fdc7430ff530fe20e8061113d2fbe0e881cd0b090a5e13c829697972f2c2a648af8d06140235fc8af051a1afa5a6c18908d62d325ccc8df17310ac61588bef051530662498aad972207d2534c3b9070128ee5308a5f166e011c59f4a03968214e40308c6114891c3e0a1870e93db0f9420c8514929b2d0402c894d175926ee4d88ada92972cf43dd8935184124e65a388f513da303440c491796761eec59d874d106e280a2e5c08d0b9522ee37688ba8ebf108c097470d8e9a2b0c2bb44f18efe1d7a266cf8b1eee250c251c9e10d49113e61f8b3a88870f9420d8960820f29a4251409d966a041c04e8314850b2ce459e894b050a1b5436984cc850b) (q (ReplayFast.packedGroup 6 0x1c0c23c4ae197a61f922b7ce7d197903c607880ed0add106e7458e7f0e6a210c7498b891dca199c3528ae084a3106c5a78251002a2e6a6d1cb411b462d126d6c433040a2a3a6d1cc9911161d4a65ecd111a892f3e6d58604899b3b1426641f7907207dc4f3cb370d8a29aa0fbc8530d8a07dc4b98d9b0d12368c489cdad04e2195c4ca8b431106297c5e78b1b13ce05ec0b389130d1d09465a0825119792f3e5a18ad311d6089c23d8bce9b5b038c6034da390a6368c0fb86c512e62cfc5a284430ebd368e36281f7121f25cc6cd825d00c603a41388651096e243c2268262921f2d0421189730d8a20e4487893b015a093c4cd4d9b81de03b466441f783ee33861a3834b18b22d0a3afcb41054a280a0fbc1f70ebe0f5c64c8b448ebf1d7c455875f1b36080410281f708161b146708b47111a30141f28a8f168933863af81f708161b1441c844988923384629475f9b3607dc2058063167e10246d1865d968222d4362825d1072214c211865d0d6602843af8149133619ec1a84da383ee2cfc20384011b36354636c8203040e102c362825d00c630144b083e50e0e111c5a386c98b460ebc68086b314f5111e362895f088e23f41468c068d5f2d1c2d884510b1107de0318d5101ae1abc0fb86c90db21ac45a28b431b7a24e42de8941168107de3578b471b9a2cfc6d186d9070a0f645a18a5f18b226c40fb46c984ba36b2357c6af168a14e45a046af9bba37346a885e181da1b1412e883900c60d8c5a186af0d621b2435981a50bc11abe59f86d900c60e041c28ddf0d66024c041895306320f741f2888c8bc31abc2f04ddf8dda09740318a69006a014418e86f51ba537760d98c069b9b354407680d71b9a377c3858d071b36377c10082051aa203b441c8ddd028b1ac40a2825d00c6214c6e78a890a7e2d02683cb471686341c5c18de184c632e665c863e9bbf366c5c88d5101ae018c2498ddf0b9b2d1c5a18c5911fa23fc1c8828d0b99377e6cd8201040a354407688391bba374635886c9028b1acc54581a50dda0512364c59304ba018c101820701da035c362883910a609c46e786511512168c25b8cfb084e317444f86c91ba137766cd8dd98db209740318381070a0a04359803500a2214c6e9c75f1681374653582629b9f02840a38415025d37361e18b449b3709740318d9b1b532b2c6034d519b522d1c6a88dcb995a2d0c5a389b10fea0d726decb4718e6149447f86ac9b5320e46d48b3f0de2368c6c4c6d91b120e0a6d4cd510d8a097441c80631b4636a460380e31b960376376830b1b7a03740758ba303dd372e6d1820504022a2c36c8b41191e2d126dec6ed02ae167c19a896d01de1bd409286750731323e2d880a1191d36c65a082a50846280a6d6cc070366366a33ac271034a1944359867500a21cba6d4c6d91aa2369e0ab86c510720e041c287690dda0a042cf83350d6625b407786f5024a05243978733180e195c07182709aa320e46a88cdf967e25e45a1843b045e337c6034d9983620f026a8cd9904ba018c5a18c0701c62d14687c78503661b1441c84330db236141ec822f0cf622b423d8ab512322d044cb8d511a1d36666cc86c51b46369636c8d891b09368e60381b304ba018c6cdc43316891bc64bc86c504ba018c37683890de2037407586f503dd366660380e30f0a2d0c6c68c07168606cc41c822f0dda09740318b45086616c410282010db22a2c0508d8f87522d026c6cb47072231626c4cb3f12f20f641f18b429b0b20e46ad81f10d6216da5d7c70316cd1f965bc87e5175d2b864ec89e115c135862d585a116a1289e77e8ef70f7a129c5134cab9bd22ce459b8763055e2c246558d2c9ab70e14495837f166a1bb420588390b3d356673984df0c162ebc2664d5786ce0d0c1d84477968214ac23b4d558f0a29326a9cb410632354629c8b38999320e4664482990522cea6a7c0ed0a992efe47688e90afd12a65a284a5177e12a2549c18d06922a4a6a6c8b505b62582679c6b119e5310e29c8061083a310a6a5c1bd167135264028c19100531562d88c549a8f07a45a048f996820b6c64c4819968e23e440c48439a86210a6a2cbaf1a873a2c7494d41854e2eac18c438b967e112c1c5817e9a7f0f9420c8964998323a41a58404802b2d0400b80150ea6330264ec13d193934be3da825d0515127624e8ba71ae23362672cce5167134b659d84f31529349e20e8b41167230fc48d4d2596b21d441414d238e1614c45284d219682147464c43c396820a9443f429d8d660a741dec6b3077a0f0c5114d1f967208344694d1d8b620a941b04d1b8b62108c1528a9088ef0a942118476987b30f459b44779682147423b817c9a33220c4b785949a2f2ce40fd8363030e01541b34445967a1b442224d158a5a3102689cdc717fd2dee0198b7a85070a0c5d38bc59ae22f12686c0db05762ec63218d0b1a19241e4838b34975f3abc5d74b899d5e2ec2421ceaf0cc10b461688b888cb7210c32d4d1190863a6240fc81f0cb527ee40f8e9885770aec6dd40db8576036a2f8c5f11b6d127624e89fa8c6312743184283850627ea439c87302fd2e3e0de854284a32e3c5a08251031a1d4a066c015019930c66188b3c99f7109c67d447d88fa2d12678ccf116710e2e1c58b3e98e731cc5a34d0793620f3a49fcacf127d316662c8b46940f) (ReplayFast.packedGroup 6 0x39cc060877f141239f47498cd5166a18c415a8ce91a4a0aec2798cdd19a2113c762856f16822d144f28dbf0a72018c0d988711aba35c43c280e301b6190c327881f085a1e5459f88ab0ec61ed40918bb712aa3f040a086e7069e032422d841d1f2637a46d58b1905a23b3477386110cce0a8c00e833307a2118a0a0c0630182113c0b78cd5166a18c415a8ce91a4a0aec66e8cd101b6190c739864f0efe06cc50487b5168a2d040918bb71e062cfc4558c0512ee038c3c289550a2a05047c98ec50ade39f44f28dbf1aba35c4745881f085a1e543b18de917d22ef47668ee70d4a199c4f08847095a00846d58302895b2cd45a08b4507ca14e4438831516822d1464c888b17761472231c5f9144d0a8e59a8b9f199e30920a0ce8b1ce639f47628b41168a27946df8d711546207c2168fc11aba2cd43ca8ce91ed61d8c3da8cd51bd2318c5f487f91ab23d4a091c53910e22cd46528d1b08460c545478dad007e097409186b70d4504fe0c38d14813b35c42798b350f2a33a47398b3f1d8a2d1466a8ed9194a16c421783150cc607bc6348de919020a8c4648837077239f42b78d5d18f63b947c98cb11df6118a04acb3512fe050409f8b45040e08040e78c77013a071404a44639f8217d465985cf177a33da04acd61012a119a181c42f09e62cd43ca8ec51ed62d143b18cd50efe35c46778d5d1ea6351c25589430bf2162c7bb87bd10ce19cc7ae86910d4212047c48f8d1f8221745db88611db22bdc18187de889f03040b78b3f14be25bc4558c970e4a035c22786d10f0209b465c444f967e22ac52f8c9701ae25bc3928b4104e2194425b826d0efe0e5c2278c3488b324f4158402f835e00ba202c83b14ba202a0b1cb37106e1d34530877f021e058a08dcb0902350e8e5a083e518c21efa0b1c1630ad509be228840c8183030412fcb3f02df36c45a2416381ae2fd4135414f8a5a06c40ff40c181822d1208dcd710bfd03c636f86b28183053c0788a5f01822d042d882a502c6046c66685c482c722ac07180e10fd6293422e8bbe823722ac5a08a5f12de220c6f9877f0f0a2a9411385571a7e1d7a078c0c101e22cdc49840f194be053c22889d712de220c5a08397115e30844f180d704da18fc32982710da233045b940c1992a0d1c67985b109e6053c7818cd50c62036c59a8063168214e415280c1168214e41a38cf30f5a114420280f108a22d0428d8a5f08a2275c5a0840d192a0d1c20285b1050a33cc0b78a5f08a2275c5a0840d192a0d1c20285b1050a33cc3d688331076046c07e80ed184214141ec887708b20e8c44d87470df6331c0c7825e823732541a3840514be33cc031811b11361bec0b1416f895a226c37d8a3481e32cdc41b8a710e9a245c078877b031221f43d084d281833e4c52f88ab153a355456d8a53149a35c41578b371aba038c0d98cd905761d8c4388b090c86136c39c839111c62bb4060889b08460ebc6a98c5512161b6401f833902ba077c122824304b607b2060ca5f168215dc3c8816f08c62a0c1f28a85151a315433b8659018209ba39ccb4103661d8c66a8d7119b23a2c7a98347085e3b647628fc1179236ac2c9858f161e2ffc2448b13085a198c4ec894d1b7e18143038bd30fca3b9477d89e112861ce44e78cf70e6a37a42e7494d854a14e46658cd68f431e8429b479f8da22d041a38b350f3e14544f68a870f3a25341b34a3981c603844184a3580c6058a256c9b116820d1c3d68469023630dc1ec80fd01da203422c850512ee0e8e4b589b108a20a942d88577146a12b41d18a390722063c445825f9a3a05f20b1cb4118a2097a08dc9b1036211445a085390f5a058c2bb872d0b5e308c26981930f422b7c08d815d04ba2022663cb4100c605fc0ca888b0a3a097a51ac78514690e6e1c889ed0735325664a8b370e9a20dc5198a7101e21eb41378659151a05e459b883714e21eb4455877f187a331c41b87ad136626d449e881a998f1bac0bac1750a8621545414179966e1d3441b8a3314e222ac3bf8c3d1be605e436986ee992b2d044f28cd50c62036c2798dbf0c8a3a2c5a087ad029e331c5db8fc11156297c7c987631d8a3c0c59a8f53192a11746aa8adb149a35c41578d5d01c6336415d89551612342c60b8dc719d22ffc3ca8489162617cc6f4842d0c0e173c5e987350fca3b3477386a50cce278417889430e72273c6a7c8b91b562c62663c451192b330c1704c2181fa353a54ec45d13620ffa31ece7d0cbe10b455187e50cc63b9431e486d926a308229ecb37106e1d340678c3a88b70b6c627414f966a053c1708a9d08b50b863d68bb6829f32540a7806305c20fa466242e185c232520a7c9b1166e1dfc0a742e1966a0fe44d88cc714be14f41ac80630e0202046528c7710da06c4170818d03f121b656b81b303f206344364ccf98ce2a6a64aca9d166a116e22d886d8102333c5a045578e4a155c138886d04d930ee5a18b370efe29843a68c951875335e66b843d040e1ba2662ccc51681331e6638b409bfb2c3c6964dfb83660ac26fcc3d917c937de5e785ce83ef1eb40fb40d1883a1d4c0688031025937d64bc88ab1839349e5a082db1a4d37ce52f847b149905e652781791b9937be4558cda9bcf1fc42be4de5844a34226f1c6b30a3230fa5dbcac3176d377e2d5841f188937360ba8a8288f3))) (q (q (ReplayFast.packedGroup 6 0x222c2ab86b70d8e2d0c2d882a50a72135c19e8cf50f0a0444168822707ca0814100826d00be07941888887095115e659b82f10da2214c3d68b4504a22d1c5a086c70b6214e420c83590f1a174c1f585d707ce1ae42bc806110e115e61528539120e30e41b342d1966e2d8c5698cf502fe11ec43c82d1008e012451d8c968aaf2e8c59a44779db210bc33144639a862e2219ec0b3016a1e1c5c040198042007c00c8b350192327a178c16f1aba219467482831bd2343415d8d0b16da2c4c19e8ec5085a3b64217866304a22d1c1a38e8b1682108c59b87631f823e4c73984630bd62c244648e7d0ade3a4c7728efb1ea60bc45a28f6b01fa315478189e11966250c40b8f7716c219cc13e84768a9b09f463c446384a22d1c5a087ad166e20e41a38b450a7216c44a086c508c50cf63d6833d04a22d1c5a280fd193222d4282453d90e2313220dc32b17410cf67458d5d10ca33a414182bb1a1637a45b68b370ec617ac58488c917a62cd43ca8cd51a1a2c4c5a0842300c236fc1288fc1168e3e4c76c8b451ed603f41c38539054a32647818b3f063222d44b78b431ea6297c39380c1067a2d2c20d8d7117d10e1e5a28d1d0b620a9429c888b084601841c3802f06461ad41888a8716a9144e3db8785180d141660387850999134e76c8ecd0d4a1d5a266cc0715d61e1c11344ad9efe3e044cc8bb9145a204434386950a261c6c2cb447797b2216a22cc0a307720ea2227c28d08b109461288b45168632bc4dd439b8d7e322a128c25116820e6c22744638db2166c2cc825d0366345a1cdc39b13622d0a1cdcb37168a0d0c3dd8ddd180e1e143c3839b07221c82227c251168a1eec60387850f0e32dc1d1cdb1167d0e6e29c806108462a5c3cd86b318c90ce65a2888b176909465a08b45054a14e459a8b370f7601846d88423195e2cfc18c8b43158626c41288ad714ee06cc4388123066636b454780cb1282096c19c8a9b048a241a199c34b19450c0e5618ad485a32b645be42a38e5a352214bc0230042351a13ec0190036351a136c7850da21a6462488ad167e0e8c4ae4175968e1eec22b851a812b2d0404a8b4715861eec0318939168a108c29c82a502ea2d0404a8251166905d659b88370e9a36c464c8b3f116a28cc4dd8dbd05b20b7c2de8a91014e05d423b425192722d1c5a28db1167e0a942118ac30f7631644d888fd11fe29dc1468a911962029c0db8d2102eb06343d14171968e1eec65041639bee39fa060cd19167d025604a8b37188e025459b8a610efe20dc3a6810f0b66035c1388659151a058c0b88b35009215b406088ab02f209dc0ba87b5166a1b4c47b84d10dce0d143f94175994e2cdc41b87b502e9058e04a8b37188e058a0bcc7b5019629aa0b8c171012a311c59b4159915605620b8c095166e29843bf88370e9a043c2d980d704e21964546816301821ed40bc41598efe29ac3698df2828316c41a385890d6214f2094c977127d03f65a08b451a3a368a070c81117ad025606080950f6a135c0b780c1012a1b445a28b410a721ed459a88530d6e26dc59f806301c61e1443880e117fa2d145a085390b620a944458cc508320c643a983e9153200c46ab40e1968a1b444db8b410f6a048a04ecb45054a0d1c2d8853914be1ed42bd8ac307220e6c3ea87d30f521e4204ac16f167e22ac06087b50252025407086d31be6191c3288659096e2a3404e8b3f01c21b4c23d8acd115637cc0d880cb168a2d0429c8a5f0f6a2cd4031825d10aa30641a98d99150629bc0b8893d033221dc3948c210b2a153401686a717de09b204ec54316822d1467781b10a72091c07e888b168216c42118cf90062348204ac12902de113c06080631a5e2d145a085391d163b1466a863101b62cd415a8ce91a4a0aec3218e7319ba193c668881f085a1ed4672818d013a02541a780d1189d02567398cd5166a18c415a8ce91a4a0aec2798cdd19a23b143b18d7117862d144f28dbf1612371c0ac856f1cfa1ed45db8fc101b6190c327881f085a1e547818095036237a46408f93106e35745f48bbd1d9a3b9c352866704a1025659f88ab180a1a9c781876309e6335459a8d7117862d144f28dbf0c620ad46748d251612371c0ac87b5176e3f04697853919ca06340c3834501b60aec3218e7319ba193c6688433091a0f4413e802116d205047c98451036e2a4c14b8b4508a2073c64d8033005a025214bcb7b0e52147414b41419d8a2a8c1998b79103e10b47b58e7d1d262d840a0427d968a34bc219853919ca06344f28345167e22ac52f8b3518ee1acc01980c7011e1ad426c81cf19363e4c52689b319aa2cd431882b519d234943b18d7117862c246df8ec501b60aec3218e7309e633743278cd1103e10b43ca87b51bd221b44648d5d1cfa15bc5f48665177a3b3477386a504a332cc45c815f9b5612aa04eccd5166a18c415a8ce91a4a1d8c6b88bc316122d145a0853919ca06340c389e5068e0944781809c81fb032c54d8b3f1156297c59a8c2518f20c54353819f0d46012421d850502be24f407e874084ef2d045a28d1d111634820acc607179d05067a984cc82532d145a0816f167e22ac52f80c10f6a038c3bf87850c8e27943288655096e1a1434581410da628dc412847b10ee3084136843b129223140ac827d0e5a2f4413b874b025215e20a0ce8b02de) (ReplayFast.packedGroup 6 0x114427e84d50da611ec0a0426d87821d2424987ab08ca29bc136895504dd09de41b87ad02b109be5a9834d12d62592136cae7145d094e5a2837b0a2e0d54129426b8f2a33a46d585f684a72d1435a82a102f906f614b854c82eb061c672415f966e20dc530874d0efe043c61e88850f5a24d42cc854304d61b4c42a863f08f61a046e68a5082a31b444c6878514921e1c4aa895c827336fc2798d12823320e435f81f71471041e00d80fd858e310c36289850a72018441c8b671902321412e81b3051a063421981991bc5037e4f28b44813b1e14189875480ef2cd4362877f0231006e00d80fd0f7601dc5a2809d01be1174228845719d62d0c3fe8c7281bf01dc28d8b40813b006c5a2810701fa2d0c00d8077168a037c04e81910a5a114423e8b40813b04e45a0834b15862cdc0d881910b7614b4152851b02a2116466584a508ba131c367889b0e8e0e440c787a301520ea41b28a910db20d9c2108b8b097a143c04e4139968a01dc00d8175168102760d886e914461f9a03bc0fd013a307c04e8837168a03f43dd80df003624d45a18ac30e9a22ec09c826d04a6057c561801b0a5a1eec2288ca5030612140c3839300ee06f426a8b8f0da61f243fa826e82bf057c6de413982722cfa137c39118d504e607e87bb013a20dc5a18ac30e9a29c449a8a070da61e4409c87c90a8509b604e874d01fa2b0c06f883718b6205461b425388a6015446e88c10dba32720afc8370f760e544d88c590fee33aa070c5bd0b6227ba04ec0fd16862b0c3dd8b45013a006c59b89b114ee0384199879b01be27a447e88ff0812114c11d828d180e33bc18a815f08aa27ac4a2894682bf2cdc00d82af03622d143d38b4081c3027459b801b055e2d141378b40813b006c07e80e104a60ae407086d100362cdc1578b3f01fa037c1a38b4508a2275c2d881e5088a1eec42985c9174614b419e878516820e445a182a508461e7c1d7809d06e60a12070c0e11f7e09dc2178ed91bd22cdc3b18d5d19d20a0c07e82b904da2c2446488650576136c5b68e731d8a15bc7728efb09e636fc06d86451616196c73e89fb108611dc78189e1108e037c3ca8b3f055e3dac45582cb19aa35c45f48bbd102e273c4248f770ce61204433860f02bd0b2e41c86c512f2112213bcb4305722cfc157801b166e03f43dd885713ae1fa436986d504ee312a15cc01b11f22d12129c7bb10a61724129833d0f0a0c0c5a142af80362d1427d8c98853b1abc5a3859304a32d042d8852d04a232644a08c510a5a06e40c68d1e84db33a45e24253948e135a09fcb47166e06c422885b100c206dc211842b1a3a330c1a381c5194a2a5c3578941053a163c1d9836d125e0634038826d1a2904ae10182530fcd012e2288a79054a332c2d884590ba21754296804b027e12bc095413f966e28ac0c1412b897a2d42093c6d103ca0d1c2d880610846329468d894118ba049c095813f1719053e1528b47068e11442d88b37036201840db842306c232944a08c5d0d660dd41b883b3076e0e34497818d00e2053c136cb8b04aa11b2128c4271889071628781c483cb1eb442986b682732d0c53887790efa1e4206fc7ad166a037c362883914d5037e00d8b4501be041e1e18b3e81bf2d0459a8b3701fa1eec41c83fb04ba006c0d88b450a5a123c4bc86c5197e037a07ecb4701c309dc00d40df88460184152852d19320c646908d4d09d2029c431834b15a101ee6d58dfc8037006c3d68b450efe20dc53589350da632bc09c8b42803709445a3834700362d044498b44803703847818251168e03f42178ec5166e0bc436888530f5a041c35b80df0d8e3d4c5a18b41168a0a9429c84f31b7e357443287631f823e4c76c8de90d7233546b88635055e336415d8b091a1623245b6865b085a198c00d84f7008e01ec1688e751d1618f200dcb370da2214c3638b450a723f0459f82d10036007c0118c7881c32d041288b47168a16c407e8b37068e1e3436c8c57085e3b1406f82f110a61eb436886c71ea62d0c29c8f6b09e636fc6ae88650ec63f047c98ed91bd21ae466a8d710c6a0abc6d58cd90576317c3028cab16da173c32d8e7f085a32f43318ee501c21cd426940e197722da407080590ee103f617880fd1e0635744328251168e2d045a28ba319aa127415d8b43080a037c3688f53054a14e44458f6b0f5a13cc6df8b370ec63f047c98de909ae131419e8cf51a1a1e146b8822702222aa466c826d07ca263c59f8e751612017c15c831118aa12b203dcb45030e01ec25440fd84a22d1c07e410785e2155a06fcb3705e209445a38b410aae0e1c0f2842f1db23b146f48d5d10ca1eb417882af0576342c5b68635166e1d8c35c8cd51ae2336458488c90cb610b43318251168e0d1c2bc8f030da2214c5a28b410aae1adc3638f53168616c4152853909e636fc7e08f9314be0b2c1688107030e11742ae84a900f613246fc80de870f0e1c59f42d19ae233542178ec5166e1d8c6ae8ed90af639cc1688e7f197a3b9477d8cb30b2f2dd440b457b93b210bc7628f6b1db239f42b78ee51df632cc4f0881712863ddc339885b1f161d945ed833996c2350a168ccd91bed0b2e3b182cb1ce610bc7628ed91cfa15bc7728efb1966205c3058df68597011c19c805f05961c720f2c2f10af22cdc36888530f5a2d141288b471682)) (q (ReplayFast.packedGroup 6 0x2d1c539868d0f0a1e1c6f241078f7620e459b84bf0efe299c21f884d105a041c37788fb08f1041e3dd8b37097e1bbc45481f70735033659c8b3d1676006c04e8b35168e1eec362883919022d1c579881b168e258c06681d0813b02745a040df966a2cdc4228b3f0c5e25e408386890d86037a04ec09d1685037e59f8b37097e18bc533838a813b02740898b351676261406f86c51679044e59c8b3b00362cf206fcb3f11062b4c59a89810d12297c08980df08d2052c3a38337115224344fa86270625044e59f8b350c56045c673409d967a2cec59a809d167e2ce46f7801a813b2ce459f809d1686297c16d834f0bb22cec59a8b3d083a01843628979115618b45a28b3f12f21eb441c8cf310521dec1c7876e813b027459e4107966a19ec1d0409d96760274057c01b1671027659c807716862cfc59a8b3b0f5a02740308106813b2cd45a286c5166a2cec59f87850f0e03043d68839002b2cfc6f78539013a018420e8acb069e32142cd818d04ba10cc0ae80150a3230fc098812d18f20a6c36f8c1b1a821d4c057809700562a241bf410794be20e42cc85430d821af46f9847b1152348c60c89dc81c311ac5e58b4c81bf2cfc4c089b3136a05fc4548cb481b71f3c47d8544819b1f343c2859880ef2cd459b883f00ed025659e80951685030635d8df4813b175c6ef40998a262cf204ac095168a03345a04095813a02545a28b410a720a945124095812a056404e88b501322cfc52f80c1167e220c4b78b5c81830f5c00d8099012a036c3c28787062622d43d68b3f1106297c56986f9192e0fb4060896f051a1db4089872b178d036e04c801b012a2cfc5cc88b50132025459f8a5f01b6012464b40db9682018404e80c9175622d43d68141012a2cfc52f8b450a72056404c801b07da03041eb8a4d08f6036c36a8c4d192205d206dcc330b05025604e80c901b6056436881e510a637ec00d869f168201844c6809d058e011c1fe8b450a722fac44a870f012a0f7c438870c81b7026400d87ad013a2d041638b4502b205c4064841d0836310c06d85d30bae01845a28539054a03844ed832303060c9c1948187165e130c25240db803602640b883ed11be02741638b450a720564372833b032e06b41a989f7144a092c5d2844e81332d145a08099019b050404e815901921ae400d89850f5a1b1429c841d00c227945d78107167e046423d8b3f12f222ac52f89850f5a1b146aa895502fe21cc613843b118a18ac48a82a2813303345a086d1003601844db815903ca02740b88b450a721b941a783f90192107400c8a9b18f2005414d8c1b1aa6026404b84a90706063432640cd813a006c0b88b4101b6117406f8b45002a018429c81590dca03340ac809d1682036c5a28015136a26cc49e8061083a2b2c5cd8c91169d033643880cc81bf018420e80c9168a14e41a7829b0dbe306c18c83e701320cbc198809704b6119c49585a10b262cba06dc1591682037c04e8b45002a3a2c66a863101b605643b182b516b20aec321814100362d0437287ad176e3f04279801900c21e5467485391d8a3e4c6df8d0b02de2cfc7398a5f1156193c5268adb1ae206cc6ae85f3037a21c42f8865f0272371c2168aa30c0e2de473e8e9316c23b347738667019a097c3088dab1bd212aa066c01907f21acc18a815f019a05f212fce8b0f2a3b143b1801d07a2289c6d58de90bf107463c3839c82bf06b40c688d282b3050459b877f0b6620dc3d68c810db605640af4141813a006c0a081cd8bb205c20a0c09d0036046e5a082db18ea24e204ec09d02822d0406f409d8036097c08d88ab0f5a2d140e68ad31106237c4b78b9307da1cac5b983e50daa37cc23d8785013a2084439824b0ef6280c3938188839b3b1400d825f023637bc66a863102821d8c6b88d7916b20aec68587ad176e3f047c98e8b0f2a2d042798dbf1e0637a431a8b6d162610b40ac8d5d19b22c244648ae1039a33a45f487351d9a3b9c35286671966353a0e6cc1711ee09b460b4159906e24d40ac411b8036097c6f78cd50c6205043b18d711af22d6415d8d0b1bd22db474587950f5a0544674811b11922f4c31a8b1317862edc7e08b4519de2d0429881b100c224e42798dbf1e06058c421826b115606dc3d68939106e24d43bf8a6b0a862134369825d18320d4c23d8cf106d207340e88955127a2ed4351819910ee1ca40468bef081e21ec29e873e84d73574135873508c60a0c6ae8cd5168a33bc22881b11d161e542798dbf1ae21d8c7628ecd1dce1a9433389e1105e09f4739840d008e144420d85d50ba22d246d58b1904dd09f67628b4519de3dac29881b11d161e542798dbf1ae21d8c142827d02ba0814588825d11a622e40c989cf17a221244078f77088219cc3a788671b5617e2142cb4519de222c21183470b6234841528367014e0ec2141cb4500c2222c21180e11a422eec0538ca884b716ac12d853482a3054426b426f9172273c7b58409168a0d1c1b38f5313a2120c5b48415079a0bbc616426d91e6094e14684d682832cdc41b874d04be28cc13b81411682006c129817082832cdc41b874d04be28cc13b8b37106e1dfc3d6854316822d1429c8b3700c2006c41b877f0f5a213412f8a710e9a043c2d488ab146604a412e884f10aa30ac1368b37106e1d3412f87ad003628cc0b88bb7168a) (ReplayFast.packedGroup 6 0xa8222acaab154e282a0b4c1691425001e5a18b3f0312115443e80070b2908ce59a87130c561e0c2388b3482d305a450541eb967616bc5f085b6824307ac0908232895b2b0c59d44ab9d5212a673e8e92894b02ac096449f84960eba24ec09f0185126602a81f4892f203424b446d901e11b224bc81316a511c6315871308e1124e5a18a5f134e1202241c69b097512065a183fb08a911f64b6897d060511e659f8511008e0bd2239c6e903f511b63ac880688d729645294467966e0e3c35981d888cb18a411a445d8da22cd441c87110d0625e41a8445794ea2cda197c779065d0b563ac82d488ab2d0c2b2857710fa1d2c0c4445392d625dc1814451935626b40bf444f8d2a2044215c80917ce2012207c5b50b7e15121fdca1b143a06221efc25d0b350f465a385b50afe0f2e10e821b02f907560ea8b9103ad0ba659b8043040a076a160cf830c31069e0d38e8e857f0a3c6e14287850e367a13fc27f1af50af613f8d74856f0adc2158ede856f0adc2078eca856f09341fd8ebc849b09341ef8ea6849b069c1e88e90834f093415b82e9034e3902126c24d1cf50ade15682b70796381a156c2ad058237c2156c2ad057e376a156c28f057a3712147c28f055a36ca147c287051e3682143c285050e362a142c27f050a35da13fc28304fe358a21fcaff12050aae2f182aa83d707ac21f423383d633b411985e8850707ac141849888933ba4780400b8016365a222c00b1b2910fe6768282859b3f947f442a1854235fa159c2a11af9002e150800b1b01074e0e98d64854310fc15982cd054218da21fc1d31ad110ee0e98d6688633e542f2442b9d8e103e75c83fb9d460f7e74683d19cee093612681a7834e0f2e6f682c19bae0afe6e082bd9b5e0ab66ce828f9b0e0a1e6b9828584fe357a141cd03046509fe24f8497057a0a0c15641d3850e0b040e98d29051d08ce11982bf050a09fa0b5c1970372062c0b543498fea1fc4505432f832e0cba043c195011a0d2404342d1832a0f2a0e3c1c705a10c8e19181348763161c5a341c183822c1a1d0c1a30eed0bd617a8b3e85e70bcc59f42c3834a0b0a0d5c1a3035507560ea8b3685fb0bf459f42fb85f62cfa17bc2f7167d0e760e38b1c87372d0c538847308d1075e0eb8b3686372ce40c2820103f90c5e5a0831706360a64013818287273eac5408fac871f2cfc17a809305ed0e364ba896f167e0b2417a438b8a662d02110c06b00da08fa0f3cabf157a2d4a0f1c92d12522d4a04acb3b15861d1c3f14001812a00040be40d58eb2203c401400b83ce12e40f1800b01a9079e6b68d6b03ce088469582a109690e1e5a38ac30f662ada1bdc7e116750d5e051818284d30d5c1344089874a02241d5437184ca09ac5a043698a0614345a84105907220dc41e8b35166e011c0824365808e2cda190cb4107ca0c821adc30505ed0cee7bf8a1f1f010cde35d8966866327044df817e865f1d1439e432396ee04c218cc88316850c0e50c8a1716a50bc65748add16a50b56407880885a32ba442c8b1c859f1f3c3e6817e859722ac4b042a985aa0aa215dcac515650ae65628ac706f90ad64e289c702fd0abe4b8896916a50aa6167817c85472cfc59a8309081205f413d82f482072cd420480910205002e0058d3c8543002c69d428f801634e2142c00b1a6d0a0e0058d3484fb2ccc324427396620aa2137cb2d051d09b6055826b884604b2134c35b02f9099e406880f1022204c0c488d511b22d4a132cb39190d009659f82f5004a0bf2005cd311a661d72004c00b16560022130c00b1652002212fc00b164e002212dc00b164a00220fbc00b164600220e8c00b164200220dec00b163e00220d0cb150015066e580800a8327268c00541879342002a0b7c99f0015001e452800682d32274003400390d6000a0b2c8690005058639b800282bf1aac003415d8d52001a0adc6230005056630d8002800b001c30a80048297001c3098004828300242fe800a823317bc00441178bda0022089c5530011041e2a8800881e3153c00440e18a92002206fc43100110006139800081b709a400440d184ce0022066c265001103061308008815f0684002409d8336001204ac169000101de0b2800080df0584000406b82b60002034c06f000901960358004806701a4002401b80ca001200acb3b002a025459c4015968a00546d88b38802b2d0400d801501be2cea00dcb35167a1b1459a8b3f013a2cec00a8b3d022620e43da859b04ba2e8c59c80611bde10743e287b5180e37741468199168a14e41a984330a32034461f80f0802b2cf459a803316762ce404e87b500ee301c00d86c5167e1e1c060883901b600545a24033966a2cec070809d167e02bc59e88390f6a37bc362859b00662cf438486bf018100ce16d834f083a25e412e881b115602646038d4b147e1e1c59c89551976246c69383f30a62092c0cf803307b632145a18073118a03343fd874b00fe31f402940c181320302057cb3d015d03865a18b3b167a05c459d80ae819b038459f409d967e2cd404e8b3d019a2cec05780db9156336c5a08b39168e1eec41c841d00c204645a38b39022e041c57987bb1072172c06d8819051a2e1442688970a1602b43858ce5032608e440187cb0fb607dc35f87ef1bce342208cc82b139627244c9817f051a1afc0fb8830822f))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf40ce85db166a01bc257c0cf07f508660c1816d16762cdc0198218893f1b141e388bc892b1a9c4bc838505022cfa245cb3d14f6072447a85c2828305041cacb4313510e365a185db0a6d0c661ec892b063105060038197167a157c2b385730282226436a86d306d6065c0bf83891162169a1c4c89106d10dae36a81970da605fc3628b3507b224ac43c8b42828305cc0a0819707220a2659e81c88427224424f4141828205ce6568b3a8283001c2ec8b3d0abe15c42b385750ae62cec3dd8909166e06d40a08839166a0dac0b98b430b4a15dc5fb8b3f0a220a24023838911d2084c1c68b40828306d41ca88e902810e561b5817300d22d0c2d285770dda2fdc257837e8427257c45a821316810e26204838486d710e43ae814111ea2a9c2678a0f06d3092c2e1435b90a61ffa1a0c4231681076e0ed8b4284ab02ac1d54219967a085e4d481c884272cfc0b68047060a0be2108cb370a22044a105c7bb158a2aea0edc5a517c615920e4c7c702832bc455d4113808e075a085cb3f05920d6a003c0071672041e2988b40808322442d34033967a20dc2404007806601042e885d50ae215d400340f793722312066c25d091901be41c8b3a80372cfc2048478800f247c003801b167a10e40378b3d0c822cf43bf8599129d01be59b834116761eec07b8045967a09542cd8839042e161a00dcb3d1676011441b801a808b2cf43dd806f00da0ed459b8045107a166c12e8b390d6606040ed836b06c5006e59e877f0f8e1662003cb3d000e253c036806f167a1b1459a80cd0036041c59e86d10d8a2cd436b83b50af20e5418a825d04ca07ba083cb3716ca090c0ed81ed00ea08641b3401b967a1b1459a80cd0da21b5c1da80450af20e541b3831504ba006c0854007923e2cf436a81970da605fc3628b350dae0ed421c89c91162001c59e8641020e095410580af03da0d9c1098b38820f2cf43bf8543129d001e59b816d02e60d0418a8b3b1686067426988270f762b0c41e84090d4e033c3bd8007167d006e00d81ee808b01bc0368044819b01bc0368b3d167620dc41e80458992077403a8366800f297c0034033832e2cf42e885d50ae215d427284e309ba072459b821108720edc0838141129e082c38f86c50dae1b4459a8889008a02bc0668367006607ba022c1fb0089041e1d983b7167a07b41b48113167e2d0c1c488990daa1b4c083817e8713095438f894e86d7006c1b3420b84aa082c59c425584ba07ea108cb3b03922cdc59e87bb0af20d9c1088b3d032e1dd45a18ac30e9a0dac12a4211967e140c5a1821107120952240cb3d155e0e443be8598820f229c2a781ed020e092c53243898d8a2cd21b5c6d5191109565618b3d0f7620dc0cb85990efa26a45788391157507261b58511167e1dd459d81c915e22d0c036875d15862cf43dd819d13522ce40b58481091a204412a41c98872072459c81f900b22d02085c6c50dae22dc085425584ba201a10bc03f166901062738040842307b40aa8211167a1b5c368821684232cf438f825d16720844245421783da085c02a8b38842f07bc022c255167101063768b3d0ae215d44a784ef167a01042e885d5008a190459b81b5167620e459a803f0b0e03de10b821903d9011659e894f0dda13e40da80691686125426485ab008a03dc1c445ab83b6160e1028b3889f32cf44a786ed166e16aa277c4ef166e19042d544ef836a0dae1a0843906ce15e21a0c16d06cd03664d48aef157503062cd825d03f901a659d81730a7632b2020c5d10baa15c42ba80d909de13e402084f909de0dac1b786ed0ae215d40608b3f167a0d04021806900362cdc41f87c711450d0659e82f3005201941a088410c8207621a0c8a3129d03061b3857b1685010659f836b06de1bb459e8b350b060d9c02082f3005201941a08b3d16761eec37681ed0182076441b85ab892a2d0a2d0c89b03b5161e41b883d03b1160e59d87bb1686161c41b883d0b062cda2c3cb3b1586125429d8b371136011c21c807503b5160e023855281b32cfc1b5836f0dda2cf45a182fd004a0bd404b81830af62cd402380e701b22cdc59d8105114115ee59e894f167a15ec59b883f092915ee0da816d087215e60c08b388123241404883808abb1b34241455795e215122a9c1d7015e076222bc51108ad154659f828105f9021e054808687371e5414140d1968621dc1cd40c181a203041b1454f8d5a1bca257c289167d074e3198d7116722cdc6ae876303a621ba1c9c4af0bb90b061c982c088630e4c218443b8c6610ea159c633056509fe31981d2843f087c319827e854318cc15041a7843e18cc39d81a6857f18cc10f82be856f087c39d8633056d093610f86330e76093475d42bd843e18cc15e42ad8c66087c15642878c66087c14342858c66087c14242838c66087c14141218c66087c090428f8c66087c1478dc88a930e4c30f41bf872606fa2a0c3930c4914f61c985e68a6b0e4c30e4533895e19b228dc4af0cd514362578f4c8a1712bc7a744e993061552269cb35027a00fc08544c983ae01a40ee44c794ae29745a944c3896a06a45a844bf91de23c40bf44bd9f160cea25cc21f0c6635c414344b5864e0ca45a8447188320d0c1d244458a6215044558766801718cc22284b51ade1d44238800a896b0acc00544af9e86270c7a2447183a6) (q (ReplayFast.packedGroup 6 0x5a20f4c44f08da06220d1c1a303d117765be8ad31685176e12b812c87a30f4410e80008baf061c0bd86f70d1d16463d785908ba739d459f8b411d1613dc58840ff81fe167a027c04f005300a44bd430186020bd2271ca4f1816292a134c26909c51546192855084db095c136430186020bca161c32505850e863ac8a1d0e96203c1d045cb868617261b3835688af3a7c750845711ae2d4a2e2c50907e108ae7548b051d9908a6114822b0749170e1788aba8757220c26e4357875e0eac14c8356853f0a7c1d245bf82b216f67bb85bb9f16143629a850c85fb0bf459f45b3934e1d9a255c4ab16090bf617e8b6b05f512c652e84c706062b9450942ad855a12c22d5cecf1dc2324a2c8c75b13b916265a18ad30925160e055893a8afb05fc171c69b05c515ee4418a5f15a611a20d3c1a703ba2c5a2a7c54f168515e643a80408ae32b8c5a9455f934e1baa07fc0ff06a112ae7458b41167e39d427b84aa8abb25cc2cf454f8e4e124a1e4c66f02b2153a1e2c3c903063bb41e28eee873b26441ce455b833e1aca2a7cf771eba11ce7c58f7308e61432272cb43110213922a0c98d12cd14de0d3860c8a670284359450b8c420fc217cc50b05f109ce28582728973182455884b8843f2ac410f41a7956218240d342bf9562182415f42b78f1618245588a29056d0af655882bc855b2ac430482ac850f2ac4304828682432ac4090428f8c122ac4147400b8c12002c58643bf8a160efa1f8c50b07e114b61468a548a4f2d1c2c48b970981016e01e805a8a371b1441841dd8c121e2c5588e8b03b9143628585410fad0e3644d85a518160e32089ca5f167e28c45308113166d10d63048ab1057a10d43a8828689932ea417944218a4a303426442238842088a285cfd315fa3f521ccc53b073216da0a6c14d025d140e14f817c8a03148427244f980860cac01944ef809a0bd2272cb4314361592142cb35011e10244bf4283956233a43ca828481232ac4141809089c705f405483a489bb2d0c52f856485070a0c090871889b31a7c49344d394222fec5094147828e06a2126c9730d1224320d3ca29034d0776514824c81a71aec4bc896680eb01d404e81dc80b7034c02d8580847308e411b823e85772d1c47482ba813f027c09944cf8eb615f2264c34b0a890a86150891c897f14dc6048468897b2d0414c83af012e0c7a259c6b10ab60d72257cb350812011c26c42cf93620b3c55d449f9aba0e244ef403f844e00fa24ecaf10f662b0c3c4449595fa16c4505448b84ca08fa240c4bf0ee511ce7c3853c83832b240e0401791662932008c011002e09a414f84190749115e74f8ea109ee236c59f43b396720edc1d986d908e511565a1830316a62b242d243c78cd20f1a21cc5df078d10962ef851a85670acc6c842a18542364a1e3c50b0a650ec62858f62827b12cc212850c80d700840354109966a04f44a28108841723a4105431981720c621cdc9a716850e4e47b855c81ef23f407b438b8f6219e434984ba871310ec300437b95de149a1b5cb4708de13021b4c05f0b010c6605a88e111222692168c67d05a1047659d811d0a7504de334851a826704cc5b7813685f33d4c5a186a11f1a15041df87c107e2188429e8f8706750bde28689cc855720fc4d7429199fe052467e427396863d4c7ae8f790ce615241df87c107e2188425e853484df185c1c941b9967a166c12e88531672018409741b5968e13045d983b082ef1b54369833082e72cf442788350b35056e3c289c11495050e59b81df16d607720a0c1430e462cd208ecbed06f5024659a8cd5073501ae18a849c808b0fec509403f92e6257a019cb3f05f22e7417b4007968615cc2af80070282047401f804502e62cf460481c90bb601ac0b98197167a2abc47488991256102414083d9012211a422b8b3b0a7600cc59b816d008e060c2c3858282b3142c7b040458ae6157c003811d007e050459e85750ae22ce40b981b9087206043e38c09039223a44958409050202440c1819d16760fec0228500819b02ac1d44045906e20f459b81b5042100fe08e8141000e176459e855f0ace15cc59f894f02b20e54066806b00da0c645a185db06d62cdc0b68b3b158611a43ba803f167223a449588f51676005c2e180830496060c13786b305220114155852d0a6209ca01fcb3b15862cf428a803f15862aec1f28aef02ed00fe0c1819d007e2ce43598587095d03365a18b3f02b20474003855f0ae2159c2ba857302b62cec59e894f032e0e444848b37036a10e426788e912561d740da88f5154e0da42e1845501060e2c0668d8e86d7176c538846909590a26298823e843302b41d440cd8eba02b405585790ffe03340c1415b872a0a242564159800e065c59e855f0ace15cc44c86d50da60dac0bf88a702b22cf436981970daa05fc64141598b4e0e2208ec141000e176459e855f0ae2159c2ba8573023a253a08fcb9d070104765a18b3d166a1b141ca8197043212b408e86a712f225cc24a8381167e1bb42bd81830902247c59b851105d22ce208ecb3d166a1b140cb811d166a2cf4037411d8b320f1c1c888e902b605642cf859d0dda04741c0837f07f60f645ce811f0b21120641f8af109022aea1e3cb3d0d8a2d044af88b5078e0f9448f859b1672097424f88c6843312b459e8b350d8a0e540cb848b0432) (ReplayFast.packedGroup 6 0x7e2082c7bb032e26f424387870722103c44740f185322ae205dc9bd16862b5c2d98ac10f0e0eac4f889f301760b3a054cb371672217c5a1818b0db20d9c0fd81f902da0c3c5c582290356287c07884dd07660f6408b837c80df25e40cb86d10152262438b80d30722189c2ce806e815302a419b8979032e26f42788b370da22ce438a88350b3a189c1c881050e16217c59d87bb07be103c12085c8820b2e0c5a140a992f2022c4de86d100ee01bc30580a90e222cec0f38492815325e40cb808b0da216743138391167626f43dd81e70862170a045c98f14fe071a03bca7d08d5004e00083e900ee00041f480a907c2163400982dd05ae039c31788b5137a13c459b86d116720f743c287870722253c043808b081e2cd459d80d3066e20e42b3826907be1acc186850a81cf18bc45a89bd09e22cdc0008b3907d206b45658b410ea601de4a7808717ba01bc59a400180020b745a0400180020b5c5a04071912a1aca016c9c30f6a1ac42b08ad480032ce41f4837107c20f9c1e8862f167a2cec1eb83e9116a0ae4016817d0002186c10d8197167a2cec3da85e5043601c403b8197167a1b443da834517ba300c6098105166a2cdc07381d7168614844d880170a95186e59f86330436065c01680010f6a179630d8b4285731ed459d8b3d116a0f841eb83dd07ce0f443188013032a08742f282b90f6a135a1b8c25701560dc215cc2250f0a0a341c88ad50a8a103c15c83d90b4e092c49082688bcb2cf43da80b3016a1e1c2f24631967a1b441f083e707a218bc59d87b507ae0fa445a817d000218c44848787166e0d146018585166a011c59f863395ae2d0a318c21b032e1ed41f383e10a962d0a1e8c3d1168d18be16d8b408c371e1c2a545c383ce170a2a5cb470a4e26c456a41d583aa2cda2a4c305063f2d0418f8b710a95141e2838b4680db2d0c7a9806c88e70f641be406d9eba11ca02bcb4100da0274182805688e73da419d84728a6b1444019450b887a07ec02c861a890f121c52740538b022ab2014c05300520e12251c4970f5a10aa14acee70cce04dc3378549052a142c29a8f8b1eee0564251432196820f941908b71063d149e3588ac30a4d15d6499893716a50e5643b804084672cd44bc823285272d1c3d98af106b90a3e1478b56800f0e540038af080bb2cd413d8281128a060c18a88c2800f2d0c0038b3d1676238a02bca65086e015c02e8183052605f22b9c257013d001e59e8a9f000e2cea2b3c3b505321e72003c007168101d63a68a04807701d41b34007967200ec0038c6c85c31b643b440078846001a01dcb3d16860b82003c03b0ae6159c2ba8c5d0102001c638424184020902315c391093909060c281fa847b09740428b9e826b04ec09a40d995860362035c06b047a09045a840d991ea0362312c75d100515e61238837107212bc59b454796821c2c132854718c10f8e59f888307c5121e6078a4c84cf15e446782668807117c2434153966a023c20181530201047e08f837e8c2f10ec59c8d711af2185a1a8cb350d1225cc1a843ab87562d0a311c8b5058e2b5c59f4621966e2cd459f8047112a119a2edc89b048e01243c981d68b8f02842e38067025d0a3e048843b1af22d646db828f0e622cea20fc7b90975029605285da8823107c2088a228c3f33a43ca82bc8aaf2d1c3e38556866f25e447a83368af3125c46882668a8304c4042831486270c4c2bc413391be150204dc3150306026c0994085810a0fca15ac2b5099d186612585468b03097430c40c7818e160230ec1851851186e0c281828bd726ac2f545b98eb627fa111c5b9044501ce039851c8afb0c4c2be46198eba08fa30bc583185d14b636a86d3127a089c4fb85a6854f018412b852c812720045f988028107020c04982a68b5b16b4111458387121daa04fc13b013d14b6211858287e33b642d586a505ee129c1f8401180c216d413680ab00221462292ca5f134e14b2283c5251822141a08ec11d16751856518839b14a5013e100804e8c2704840488bf886b72bec1ad460d851a16440bf45e9817e1d2c2f4460b966a18ac389859c8c1318ac2ce4283966a335414146018b2227dc27145ff9d5a19822fecb3b057e2f7a2fcc201028517de44188cc859b2d845ed4295859a0a5228dc8390a3504d605081348beb0ad40e442e585ca12222f9ca6d142e15920d1c1a314b5003622f846108de2514053800c8be31144462817e83c314640f042558b6a095208ec689107204722f7c553030517b636a86d3127a11442f5c879008117a63d6872d0fd9179e2f3863a8a77168429d4481824217ea1dfc04707fa161205dc0b501761202166c3bf0599179e1df863885670acc58142a185422c0a2f2c64b167913e627c8b3e884310845a3406b803e01aa2c8c9ad0b210e361c68b42865f1f0c4d6875b065d09f6031827c8af30cc42bc435b8eb60d6a2f1c7cf05190d6e34f835a84eb0a4c13a42d3848e166202dc2d300b50c6618c828c80b706bc02d45df824a0cd22bcc8a90af205fa126cad3049916fe7b4833b0cde3d4c2df43379156263419b43f182b23d747bb8f731f163e1c29a83f083a7074c57c449f893e2be2284c6d313ed13a659c8d710ec60772027c04f075d10c6531884b09d10fc60df8431077e142416683f10529153e5a18ad30a9d05a639687f50fe2))) (q (q (ReplayFast.packedGroup 6 0x11366718b46803b0a6400e443591c217aa172c44d086a3354048843b0542127c2b28b5f0ac22f341724435988e113466a809108760a8430b8583089a3354048843b0542185c2b282e5086a2f32124cde9012210ec15086170aca09245b68583886a158207bc8a711e603da226c6c50f5a1134186435f966e20dc1af44359ae22ce46748795086915766f48d7103be36fc2ae86130492185c3b042cb92d60b2a186cd7103be074c2b28de904922db418685608ad7048421d45619b7636dc26d40b78ad6158413f82a100162cec6d58db90c86193c62f8583024233a462381d281671eb405b87790e8602ca2b5c56104fe0a846f58b0b0016190c6d58db88acb002c6dd86428aaf26f42ab45618ac210ec150800b1b5636e4321864f0c2e317a10fcce90f2a087a1c3cb4713860e1c5a14561967a04846748d5d0efe024466a8a73167515766df800b1a0910c621889a8804f009c0c143d1848e01ba132c89b097d029620e80a483eb09943858b3903ea2e441e84053967209743ae80528a971b4c49e89f70081029603080a484cf29fc13344998da61b5459d8cad0bea22641ee8b4284db018413644939672085459c82570931113e59b82810a2217ba191c049008e15aa15dc7ad1066124a112cb47044a0aea032c7ad10a6113a013c065004e0c8a1f8c73507e115261fe8bd487e3174c1f8425984b2148a2a3cb3d05571dfc15544d995f61362155cb3d0d8a0aaa2a2c35508dd14be53e8a5914a914ae25a895285f7056417d406d9ed219bc03644ef966a1b14277428983620a220dac6b1158606d2057cb37015e17e2291c53f0b59103e2078b3887c30f8459b452191222ad2285c9a911c50c461f2887b12b225fa14fc17d06220a7a27cc0910bf5045e41c868915a6045a07ac0f503dd13c6030841d12750d6e1ad895487772d0c43e8a1b17c90d8612583611681047642a84968047168459d8ad3023900865a0802100460eea161c8ed06b2170200ec023003a0b0a151cb370c4206b40d782a289df157459a44bf897e2d0a264ca0f181e2832259cb3d10a6166a258c2c502f912b64be8c0484f3297c13c4493909e20c2210c34b068e10821cac46f08190b6e16d839489170a344548ad6877710641dd447984f611e21c3caf1070d0d061a0854688ff2b6c19789f687531b641d4446b96c60f744fb4465915616ca161c36705020b0a22ec70b01cd10c657e85b506b9103e0c2820103f5100e44d81d484f328ec5188279167d0f86021820503b1019e0338b46871b0e340ed8565146207520a6c839029909e626483e084eb09e413a43e990fa06221cac8b5058e0e52171c32505c50f865188a3b05e90f7e4558a5f090d0f763c2859080532a24014439d95ea216453f839c87a31c2c24543bf8832172a1ddcb41058e152208fc367023d0536341831c80ab01540a642b394ce0aca1d9c891141d08361068196815f02bc04e81fa872b16cc59f437b967210343bf8b3686eb0f642b24373916608d21b8c70b12a50d9659f8511059213e2170c2e103b10d7e3a68c8c868b0f645a183fb1352169219bcb35048e20dc1b28584861f36ac59d8603061b184c5af42fb9eee19c42dd42e385020bea036cf7700d90b3e59e86d114010ae659c86d903f50a6e010802316820b24182829b0a5629920afc80702be1ffa15acb47135227a2159c8ab051d07ee59c81fb16e207f2147c77f090d0a164df88b114a504ee59a813b050901d65388074850f1bb411742418a4614bc5a8407580ea2d0a033caef00ce2fc42a2412f8efa119201bc5b50156095c044812f006e060a061c149018507fe12b806103fd08ce33d831c8453086c10e851c84172cfc16484ee83bf0acc6c182a104fe2e520ebc34b1201071e5a185a108d22b4c59d41ab981612c2009c8ad0025065e2858b3882db237c2f640b381660ad2096c287051d045e00285e8820b090459c40f985b6188a07bc9ab072903c630e8b3881cf144430a40d3877e2cd205dc5f3168502a61af8402810f0f9430c406f97ba2cf2034c8e505c5019e1bd8b468003000459f801f858e2d02009c787051a1e14113899c80032ce41ee83e9000202ac12b812d190d0006000862f07ba0f5c1f383e107d222d400f8b3d1682039c31788b5137a0f741eb83e107d20b5c16e801302fa019c16b82dd002605f4073862f116a26f42788b3716720f741f0833700de021c37680f901f6023c59d87bb107201a40ef86b30db203c2043c8b507c20f5c1ee862f01ce0b7416b801302fa01bc19b8197010e254405d88b5137a13c459c8b4315ae16cc52f8445095a1e1c054838315720f64125856501ee27c4167408781a60e443c3863280cf019c47a8aef16862b5c1ca84ad0bc61e22033c8b5137a13c459b8b3502da25fc59c818b020a045c033803715fa2cec10587bb09660e0200fcb470b6a2d0c23f89a714be1ac459e84f10b6601dc2438b3716821c2c53f87850f0e2b2c0d5808716761d4c00f8955131a2e643c386d11686269c1ca8967051a2a844b5897707261314376830316a61b3c26e8ae30fb20f640e083bb0705007e59c818b166e217c35885c9003e045c55c837306ea02a20d5cb3b0da21174119849282db2ce40c588b5137a13c459b808f16761eec08b810501b22d0a082cb3b020a297c5a1411796720c3c18682990d66) (ReplayFast.packedGroup 6 0x22d44568c7d16820bf433d889b0a7e12d406d814280870db4031825d1686269c1b1877f013a0d9c0218301168100ee031825d03662d0c4d3858f0b261ac41b1877f01c61b1441c838307b200ec5188b6b01c214042348b7d16821f6406d853f16a2104c26180f3008900ee031825d036610cc5a189a70b1e164c0fe875d06c61c2c3bf8b410a7e14a41178047169207645a884b501e600ea022c0c1066900ee20981a8804b09740318c07036607f43ae83630e1610cc173877f01c600f436288391686269c02c80790dda018c12e83630e161194362883907720edc1b780250a3e039c45a8b4105fa14fc18284b501b602ba012c36f0dda018c12e843306c61c2c23289a703fa1d740ab86c5107200ec04e80fb06ce167c19a819d008600944b68125008a14ec45a81a103360bb203cc38507b20a0403c89a714d208ba03cc11f14622dac1758be5168207b4376819d00f20fec07585de83db060c057815581f608ba08fc06304ba10cc4d383630e1602740c1832080b3018c12e8c07036600f43bf8b43134e0d8c385878507020df41ec80590d0619ec3ec87dd13ee169407383fb013a0ba202cc3d900c609740d989a706c61dfc07186c510720d8428f8a3116d603841758be5168214fc0f680db015e047c0ce805907f605542ef436180c609740d98433134e0d8c385877f013a047c190c19d02d10bb62638a5285d3067408f409d84ba018c0fe875d06c61c2c219809d171608ba173c839064200f405186d904821ac460382e70fb207c41ec82e885cf038c35886d9040208140d881570d8a20e4185889b0f1e0bb41734321967e1bc40518d8885cf2a2c40a82e685db0bb42cf833512da03bc37a8125073219d2176c0fb04210ba651f84be85cf030c41c824398b60cd2061c0a10185090636c803d1b4d08be0ab86c5107221543fa8169142603bc23e859c81b7055c06d82430b3e0cd44b680ef0dea049439782710cae1cca060c0ef073100ee1f0803a808326b44ee403d9072337c060803d0d8a097441c80631686301c0d980e30f0a255468789a704821b646c283d9045e19ec4568041051909064d386c506c607f4385875d09a6060433d84bb124624945054181934e22b41468a5313a60102060c83901461b643628d8516860a1c35883d9007a08bc242867b0e8e301c071895502fe11444568040814706c4051403d807a1b146d2803d167e03040b0cc0703660974031814786c61c2c2328b42818300f43628da5180e06cc051c25d0b1500f660380e30f0a2d0c6c6806304ba301c0718161168635c43bf81d30aae0c346ae87851f2637a40d98ed91baa10bc76286c5107236ac1178c5f1b6a1bb433d8b6d061e05fc456847b152a3d4c32d842d0cc60cec01e820504022a2c08f85930b1e028c259824081473da43158fc101461c2c2328e751cfa34446a28ee51df61094337850d1f163ddc0ac84a716ea33da051cf690db2080c19d8f931db210bc7628763018216d40518d8e818336fc4298ce9090218142e78e7f1a2235147728efb084a19bc2868f8b1eee05644f08f0319f610445a08a23096a051a01ec33b1db210bc762830d1bd2074c6b885571b56317c5b68dd51b6a0c3c54a865b085a198c0cc88391ea63e4c362825d08660d8c0608f690e161d74073846514a639d473e8d111a8a3b9477d84250cde0bb444d85a113aa0b9c174803d1422284c6c2836715fa06041b0817c85db3da419d84a11f8214347c58f770956056467b84a685cf16844ea82ed05ce28441258165063e2d04190841912b109062e38427082a288a0b0c0631072097460380e3168605841e08bc1045e1bb427682050402080c545811f0ab2164c2c7852b0482214c20a8d008a5709740318b410592148c29544ed80c6097460380e3168620e40b083c1036613b41b14161968e0ad41c8816109410f06031825d180e2d0c0d98839045e1bb42d7806304ba301c0d986d9078116be1c085930b1e162c1018b410a62103416485d50a55162e03183c187822d02143c2870701128661b8cac8937126c2508ce486bf0a344118a2083d72cec569822f03d60d7c2d745358a6a2cfa17dc8a90a4907264d481c8804f227c01340b98c22162c77e84a7084a0bea05ac0b501720bd45a183d908a20102267cde916722cdc3b181d316120c3c6964233907208ca02cc20500b201e21d6c17f12aa224446243a7874e2ecc1d643cb82fe0a34267416b84ba07da007c00f079605aa2d6cecd1d9e2c44762896f1ce90b8e1718b3e8b230e5c3728b3680a7201402988028b1b296c59f84f71681161645c82f68b070a645d64403967631fa1dfc8050b02024a18bc70b03e60c5a048c091174e35c427c43b5848e161c51885dc86bf091c201420d841a2ce21aec3b104e508361dc83b504190bc64c4828b92d6259a0f3c1e705e20d72135c20504020efa0e4cac111d2072212dcb3714e218a41af41f780c209aa0e8cb3d09321f1c14541bd83ee07440de825b05e2142a090c121174e15966b884808ac312e41508bb083bf077c6dc455783be36ea005c1df00150a861508dba89730a840054389897236da048c091071110ee048843a824304841c440af815e2ce21c3c46f070d0a261448b388a930b1c2a4436191220d8219bc839066d05360a68b348aa3154459f407580ea2d0a24fc557168d)) (q (ReplayFast.packedGroup 6 0x1cd47668ee70d4a269c33389e1084a03446b881591aba01b40d3858481df36fc30280ed9ae20af2075c453127e0c0a074c5b9075903463d688370efe1d342a1859901a2100c49e40d581aa37ec59b40e594a6099c2ca40e3844e2c6a070cafb08d9037e2ba81c080c7018c104843c81bb0d5439440db87222b0c10b40d98476151206bc7bb01b103563bf82b0818713cc5ff40af8d8a02bc5b340c19ed22d0c7a9833b0c5605643378fc10b7902c63db87850a3502be3d68002814b06842b840a38baa088a04ec519014a05f204acbe50d6211ca041c49b1489009e38581f50dbe10dc0c2802680ab2bec1818891142a13243ae81f4809b0fd416381e080871604505402985de0c9c014403d80d20c4a01dc0ab0636015401b40039072000c4f3401f9586252c10b400390a61b1400189731b361a24489800312e61b1400f834b00761bd437e82d11992035c1a382248077010c00f834b00060d0c575401f90a6010c41c80030d12018c12e801f012a13bc06b86c512e6366c1388651096e098c01e828f1072000c344806304ba007c04a84ef01ae1b144b98d9b04e2194425b82631261007e4298043167e00ec026801e8077000c4b986c5088620e46cd8063009a00ec2cc83eb01c61c0c1388785044e093c1af86571686259c23d88790b4e265412688551232059c347403b8d8a25cc6cd868910721c046038a6b09de038c01d404d80061412021c6c50006243a01ec0d70f3200ea012c25d014224ec214814906a1002e023804d09dd000e67088390d8a0094205800307ea2cfc1fc808307b60f540218063007a214c005403d804a000c1fc840b07ea2cfc1ed83d50086018c04e88390d8a020c03188530079027642983d50406081c1fb83ef168e168c1ed83d704ba227c25e86b28017097444f84a503de1c0c35981a515f6002a01ec25d113e12940f787030d660694578800b81aa00f40c44003813a22ac04e8f0300860804102802508163b143b186c51ae2002c12e883900c6028c73980af168e3f040018f93111a30141f2870702f600dc67480951b7e2a3c2b5808309e6213c7b48d790c8a0acc5ac8d5d0aae12044888b090c9e371c5ff881f085a2d0c7a9893f06762d04745827d1546195c6f4899511921a3c73e87e504c23a4c14a8457045500f60a0814c8007010c012840b0d8a097403189610e0e000c06f8dcf0d6603745a0400380c61b14012840b12c230143838839013a097404a8083000602c411980c080070094031825d0816010c04e80af168e1b1460289610e0e02541f280db023220e404188cb0db2030c5a0827d051214c432a875d007a10fc35981d71a02000c0b284951486301a06ec3e500c6160a06dc3e50db2080c10386c881871c1c41c837f1ab61bb406b831d018309c432b89950bad028e0218203040e0804102802508161b1412e80630802101c05180af804a102c22340a3968e168c4298c0508863404485409d808600942058063167e102432e8025167e101c2008d51008709740318043014636a40a3409581ca03d2041c0ef0c11010e5a18025167e10241fa840b0d8a097441c8063014636a41b1843303fa1c2c3ae89a7079e214c427885507ba020c07489f70c8e19ec32880ff0086167a041c9a709c6258452980e30356191c0c386510b3a12dc076826280a326141d64025804a01165a38af1168600d65a389a918e5009601a8b3f168600943858465020d00966ee8035004a178201ecb411836020c1f28d4c806b009407680d7006a01443858d07007a01441008205004a03b441c80450289014601e8b91004a035c03185810b9a00f41008205004a03b441c8dd1008b00f46ec4035820e00f401a82810d66067c36c804516862e4401280ed1072018c2c0805107f602743588094813b00f401a82810d66067c01280ed0db201145a38b4307f60f6406b86c5013a0ddc057867b08a22f940ed88bf1bc102be07680d710720c2c2db8797102a030c429827118b6194418e8042813b00f401a82810d66067c01280ed0db201145a18b9100a20fec03185811072025614387f5134e0252028cb47191e2d0201ac03d0db200941c2838303e220e435885b701da097403188530e5a0694359803500a2374a04aca0f00f3092c43f4045807a1b6401280ed01ae20e45a18ac3008a141c1c8874700f20a042ad834480f307c404a4045804a00f436c8b4301ae2b0c076804505021acc0cf83450e8e01661c88216808b001c1c28563081a2d02021c4b704c500f601280ed01ae097403180a31b520d8c3858b4308ca269c1e78de080772fd41314025804a2d1c01e8dca804b20e40128b3f0de236241738025167e0582012c03d0d8a097441c8063004a090460380e301ba009436c8201040a00f436288391516205406182431d8a301c173877f061a37a401282411b5635c40ef81d318be2db46da830f040a080454584f3152a196c21686d9007a0e0c1ec878501c63d4c5a186b11f2610bc33d87d908f622b4146846914be39d473e8d111a8a19945a084ab1d9a3b9c3528425191e14843158cf71f82129c2df4025807a097441c8063180e06cc3bf843306c607f4385875d004a2d0c4d3803b0dda0c2c44d814302a900ee01e82e7180e009401d806304ba06cc1b1870b168611942c785930efe038c362883906da010c51880e7050a) (ReplayFast.packedGroup 6 0x95436c825700c200440c581ad03f9008676c8020807716d410e822d053d009620781fb004708141de83568003000c5a3834700461b4459b86b916c61eb426b828d0f0a0cf411388ad096620ec1238b35098a0cc40128b3f008e00ec01186b9166a2cdc0128b3f008e2d8c19e83310f5a1b444298003168e005c2da8b41083200040278b42807717044ae8969131e2d0c5698879028900a61f28419022100960118b63067a0cc43d684d7051a06643c282270da21ae459a89b700062d1c00b85b5166e2d045b9875508461b94125821304d20e940c582370571008e5a08017054e2cd441c826d01960d4412b842300c22cdc0018b470f5a37741a3803a800b02f4002858d034607a416a83b915fa0862010c6a508c63b9200bc0170f5a2cdc01081b309ad00865a183dd1ea62d040308de91aba09fc00b86b919aa02441508d0b16da158403287ad09e636fc59b876300062d1c7c98ed90da2058426b84c510761e1c6b884f91612232432d80250f0e2cdc59a801710a61eb436886b716860f744d38b4100c22d8c56980e5028611ac010801310f2092c0a38341058e03241fe8022804b3b14217812302c610b43318cbd1dca3bec21280c113c2129c7818817003212ac0d183388047039c310402191561b444298b63044e038c19882f1131e1c1403b84a2802f357413f8ce9024237a42b082a11a162db42798dbf166e1d8c5a080031f823e4c76c8e8b16260084762842f085a198c00b8db11ed22d0c7a9833b07ba008c00b8db116860cec4d38f531ed2357413f8ce9024237a42b082a11a162db458980211d8a10b476c842f0cc6000c5a383471d162d0403087ad166e1d8c7e08f931ae2120458488c917a61f947728efb084a19bc2868f8b1eee05644f084a71e06205c16383f51bba2dfc255825d08ca11141b8836303e633ec014402385062c246d588c90c0a2f4c3f281630b9e3b945ba8efb102e3b3421284a7017203040cd85d2802f357467481211bd2008459b8763167e39cc00b8b3519aa0a0c58488c9085e3b647628d5d04fe33a409082a11a162db42b78ee51df61584589842d0cc63d4c2128b4314be000c5a388ab0f2a3a2c5a0842300c236fc59b87631f823e4c1ee85b3090e1c2c3c381b31ae217f439a8817094e056413982f7027a3c0c30780c901822c4409a8ca50a99005e7398b3f1aba09fc67481211bd215841508d0b16da2c4c0108ec5085a3b6421786631d162cdc3b18d7109022c244648e7d0ade3a4c7728efb1ea610945a183dd134e1eb45a0842300c2000c5a38f931db2301c6ee8b7f088a1e1c12e801706c607cc0608209094e0e8416688168043069459b8b4100c20394005c5130f5a301c3c3822716fe09744b98b371bba1b143448839084601840058b4300422d0c5698117134e144c3d68c070f0e089c12e89730d8a1a2441c88b1133628f41af838b09ca02b40c4893b01fd0086266896700420094359836308ba008a0d2cb4100c22cdc0728de9166e1d8c6ae8b4100063f0427b8db11ed235c4745827f19d204841508d0b16da0a0c58488c917a6158458985ff16860cec7a98b350f2a33542798dbf1f263b642fe8e7f0e6a3a4c5c48ee508921a94212866f0a1a3e2c7bb8159094e16ac6d5853681cb2d0c4d38ad3167e0eac4418a5f07ba1eb420288ab12de0f7c232844501ca1c9c3c381b313e627c42c482270be21a4c1df41a1988631e20abcd5d1ae2120426740d590a61eb40b086d101a9008614c8020820b319c08240f9966e055c29d400380061264503401780c214e42478dac8007000c3dd8c0701f1000e4de8b35166e2d0400187bb16862b0c1ee82170c56126447f88fd031e1e1c4598235002e180424582d303a20124518870b167e09740ea84af00c20d04110808d0a05066e3c383de805f00bc25840038336000a0cecb37008e0b820cdc7bb030f135c07cc785017f1e1c3158b42816326241654003817e061c05f87bb01f2000c41c8a390161061e4de88ff030b11fc5a140b181620e4207cc0bf0f762cd40c380c907f2255c637848714622d045a18ad701f228ec24c8184830f33a42b58d5d02420a8459b876305062c2426d8b350f2a335425c8643017e3e4c76c8f0311d223f447f8ec5051a10bc5a082a71b7e13cc6e38bff09122c4c216866316863d4c6b883df067604dc15f8b3f1cea181c6d8856f1ed236ac772866f055a0fc20c2c2d30545052e47e88ff051a09740e840bf893a2d0a05ec0bd017e1632002c14b000a16320bdcb4715e200d208acc2f012101ce3bf855f0063108c29882d90f6a276c60088970062045403e823f00e60c5a0b3ca2315121acc04783d3070105967af8f791ebe3f0417c41618da212ca0abc38f0d65055652f896f0bed05263768336828f269c59b8047154a04444b48971131e0516181838c81db2c24076414396c61832027cdfb0562166c146801310f2092c1da804f063d05064568318824b3b9c33380b8801b08ec006411f84760e5208cc34f0a91035606a8586820f25746aa895481f72bec34e849700a50206230845f010103d621e8239075101663d681b500b20d1c06784c08103020439440f38f5a1a5c40883be819f1ac425f877b019e0fa2068cec5087637a42b08b13085a3a2c7398fc1168213cc6df833b09823d4c3588dab1b6a23242b780ef0b9e)))) (q (q (ReplayFast.packedGroup 6 0x2d84584807b095100460008b37036200740088511168e0d1c0018409008e002c36885d5174607941f0819d0aa607645448153089e060c19f84fb05fd00467b48b470002007459b8763001600840d88b410ba20042011c531036203740c581fe804339cc5a385d91e0610bc7628b4306763d4c6ae827f09723f046f48ed91b7e13cc5d1864503a6335458582a11a162db440f842d0cc604dc0108e7d0ade3b9477d89e107920bdc40b8bbd0b9e35c427c8bce804323246d58db4803b000c00e800b00022cdc0d886d116862b4c59b87ad16c60f7419e81e509ae05fc1088a3f10f2099200ecb41167e22ac5a3801d006e096400085b5167e25bc00586d1166e000c01482c3004a00840cf89c3167e25bc5a18883166e06c41f18a5f09c215ec024889b038e075410082450045009659f896f168e0b0c3688029000216d45a1888315a606c40018a5f0afe12fc114874709960084287819f004a063c2c88aa8804b087410d85b500760a7c291822d0462009201bcb3f1156002c0328b3f12de00862a78b3e803b000459f800300b5004e1aa8409055211e40be400b968200dc009800b09e63c0c6ae827f19d204841508001166e1d8c5a380031bd23b641538dbf0ac2342c5b6801d023e021406280a702d62dfa00ecb4306763d4c2178ec509e633a40908fc11bd239cc40f8d71085a12043318b0900f604dc73e856f1dca3bec4f0815900da0bdc40b8bbd1bed004e009801d16861b4c36a845100020f7449e89f7044e21e403c85a6803b2d0459f80131686220c36986d508a22b4c4b780030f5a0a9c45583dd0e4e0eac296858913e627f44fc803f1599004e0018b37003a2d1c01b800b16862d04000853100c2047c16489a707ba065406280a713ee07dc0888c91010e004a00ecb3f12de1eb401b8c63167e2d0c094888315a62dcc45589a707ba297c26e88eb11ce04442ca82fb02de29fc181400b96822cdc0058fc1006e3c0c6ae876319d2000c02784f300a600846d58f53085e3b647628de904fe048415084db16da12e432184890cb610b4331813716860cec1538dbf1ae2120430285cf1cfe0072042cf53006e3c0c2178ed91d8a37a459b876300061e546ae8ce9024233541c4828300f6092413f82a109b62db432d842d0cc604dc5a1833b1f820a9c6df8163003900865a08b4306763d4c2178ed91d8a357413f8ce902420a8426d84b90c8637a45b684891ce6207c2168663026e13cc0018b370ec60a9c6df88c91cfa15bc7728efb13c2056403682f7102e2ef42e78d7109022f3a005cb410006021459f82e51cea37a46ae827f19d2048415082a71a162db440f8b43006e2cdc6df84f706763d4c78187950ec63f0476c804f119235c473e8d110bfe11dc09b8b75004227840ac806d05ee16ac59f8b3719d21d8c6ae8de90016174c66a85fc810b2d045a188830f5a000459b81b1000614c403084230112011c28882c9134e22ac52f83dd038e32ec1f980850af60804125832d0d660c5429681550142176c0dc40898006000402dc7ad1686220c4b78b3709ce22ac52f87270b122d74343881103d5014e6ae8ce9024236ac6da8de9061e2a52027c1211612159201fc82502bd00de0008b47000617641ac845b1681005e1a184191456103c2e4400380062d02008c5b5068e14c412b80cd01460832001c0030a8e2cd2001cb3500062d1c3dd8c070a261e1c1c8849e80072cd428980030f76301c05f40039f822cd42898cd3087635c46bc811505422cdc3b18d5d09f22c2426d84b90c8637a45b68489000206c429886c510723b643d6816119022d9c631881b190a33a45218787147e292412e875d00c2108c678848d068e07cc1e280371b7e232432d8b431ea60cec6d683670022000c2fe8e7f1a22210c3318017007e108c03085d900b62d3c1ca403f9e0600fc09b8ec5003b32f47728efb13c2056403682f70b2d005e1048b4307421eb40008531166a1b1459f8979077618b40b48189033e05340ae86b300a60a6457e83ae8023108c030885504ba2cd4362889f175e1acc14c83af15fa024c5098169143e11f400e862c8007108c67e8291021a1acc14c83a6800300043d6883714d605dc3698184800300445a08017054e1b444db80891e0600440558d711682005c1538d5d0d72335427c84cf1ea600042178ed91d8a00441728e751bd2357413f81d305422cdc3b18d711682005c15386b919aa13e458484db16da207c2168663026e000c7e08f930ade3b9477d89e102b209cc02740899682000c5a380170b6a000459b826b002202ac59f82e509ee39d45a18d5d04fe074c1508d71054e37a42178f931db21ae41ee8089067a335427c8dab099e317c73e8e8b09562db4688865f102e00842ff84a70cc610e406040ab96862cdc05581b307bd02ae59b8b41002e2d0c4d38003168e0d1c2da84450123018407a4089854a0644238823703f5004659a86b919a600040018fc11f2633a40088f0301222cd44558017168209b40658839166e02240d98c808113005c5a08003168e0d1c2118b3704aa1b642da80ab0112095c22c81970e1616cc5a140919bd2357413f84b901220a843218e7516162cdc2178ec50ec63b646b8815709022c2426d8b6d0cb615bc2168ee50cc63bec4f0843906ba013e17b84ab102d004659b8003168e0d1c00b8b410846) (q (ReplayFast.packedGroup 6 0x184288804703620b242988409016a0a3449e869d0b3625741df80870691002e5a0800f167e1eb4426804703620b2420482e30016150c63b802184ba33c200fc837048e2cfc2048579011e119a009c3ed028100465a0800101ae2d1c00780110baa1744009401d8a1205b2009c25700c22cfc11d8047059214c4204801b05c614d4009827b06520c9c0c580231882288c04783d300d50046007800101ae2d1c5a08b3f06aa047a007cb3f16820b242988001166e20dc3a6840900c2003c57d8a610efe0c8c2b682e3003a067c07982570022139c078810a802308ec00080d7168e0364008401d966e20dc530874d0efe043c4d3832f00022bec3d680610a620fec3bf8a6b0a8624f42c083b2802f02542bb4011934e000406b8b47166e20dc3a68a610efe15b412b80610a62145c0f9843d060e08542938183033e30ea007cb3f16822cdc2048837000211d43d6832f134e13ac4428a6b041624d428486d3127a0f64290400d967e1024164855115f62cdc3a683230ada043c17a803307b20cac5f2809b14360fec107872d0d2e189440e400b80022bec3d688390d8a301c5bf8b41130a206c521828d0a6201844488042800f0b5c16e809c800b1e1c5208c1c800703f4000c0050016307c5a0800d000a2d0c56187bb13520ccc00384310006003c2048b37008e000428881b1001614c416486d108b2042c0828466801b2d0400287bb0016000400186d1098a2d0c5618007086226a41998459001e0b242048b37008e14440d881290116297c00680b106061b3c1ba85a105fe0c94359400f8016001460f800500162cfc59b87bb0da213145a1812913522d040068011000a002c00788ff11fa1eec129400f8002000c5a0800500162cfc59b87bb0da213145a18007001a2b0c4d48333086211642988129036206f428a89890ace170c07586b301761b3c1ec8877113602a45c588ab14fa138421e8525001e017c0ca892e80230ad401a88ff11fa2ba405888ab0a4a29f40f3400d8002001456187bb000e10c40d88257002d002e01b8007800e00143dd800c800f00040028b43000e26a45618af1166e002c3dd8003052610840e28250800f001c0bd400b800a1eec0c380050f76002c006c9350166036c5a1400b966e00445a080050002000c005800d047610340308423070e052c60a4011800a2bc42858b42801b001459f8b4313520034059807510ee24f400f400d96822d0c19d8f691ea600342178ed91d8a37a4674856b1aba04841508d0b16da39cc59b8763000a000c00587bb00222c24464856f1dca3bec73e8ac3042e26a46b88dbf0f2a008466a85fd177a205c25381591eee3e2c27984b90c8a2c2c40f842d0cc610943378333000206c4298845b00c2108c78182f71eba3dcc7c3853d037e179c2e282c10d22052c137801d1d16183c14b8b1080432d0c0028ac30932085c47e88ff1072314a006cb4303920012005c001000a001c0224005968e0d1c000800500160a72002c00500522d045a380010042000c00287ad001620dc01280310ad20032018c42300c20dec2a1825d12760e7c43f4025968e00040108003000a2d0c19787ad001620dc012806116861dfc1cd817914d600c428486ea804b00341ff400b800a00a4005402180721b445a38005167e0d1c01085b5106e00045a08531004a29aa01cc021006f000c016c2a7168100965a18a710e9a20dc3da87b70f72113422586b1097e21dc55086ff025e096c31481b100c61e92010c0050f5a00945a0800b00422cfc0008061084614c416c8005106e2d0c3a68a33065e29c40018b47068e1eb43bf88ab14d622142a1810f0196012412e80cf03ee01cc053805906d601f427a836880172d042118001000a000c27e800a8043001401080298f5a009641b8160804300040018005106e2cfc3d68021168e2d045a18de919d215ac3b18d711af22d641508d0b16da0e5c1a3845b1e0601843ca8a6b0efe22ac2a3855f01963354018808101a100863d680050042214c1674021800a00040d880031682108c005401d86c614cc49d400b9682018429887ad106e29ac3bf84fb019608f46184005800200141e1800a802333a42b2400b9682002c0008005000604fa005cb41000200140058b37036204ac5a383470002002c002804a80172d045a38005166e002c0008ba30006049a005cb47000a002c7a98ec5068e10bc6f48e731aba09fc6df84f30002176478185b1166e06c43b180031db233a43ca8941024212441508b7f1a1633541418b6d071201ec0b1856f1dca3bec4f081591ea62d1c00085d91e0610bc76c800b1d8a37a47398d5d04fe12e46df84f30c8a2c2c09082a11a162db440f842d0cc604dc5bf8cd500061e5459b87631f8236ac07785cf177a205c17b8f5d1ef219cc17c826f09d2183a005cb41168e00042ea80050006053a002cb470016007400880051682000459b85110006011c5a18347059210341ee80d508be118419e86d90ed200b401c40059682000459b8005168e16d41a3853103620242002ce8b003a10bc76c8ec51bd239cc6ae827f097213cc6df86451616002c3d681d30542342c5b6881f085a198c5d18cd5168e0d1c4298b3f00ca00145a1833b1ea63da459b87631f822a8c5bc8ee51df610940108b47068e0004008845b0005008678189e107920bdc6b8881709f2) (ReplayFast.packedGroup 6 0x29fc00b80690da204cc0a08969149a0ac413c885107b20abc0f1830308aa02940e0838d0fa20f4200bc257083a01840134007934e000452f85b31aaa29343c3803d04ae107403081f5004e062c0034005801603245a0800b07f200440078013000a2cfc02382c7134e2b6c3688017146207941514017801e0044005800d134e2b6c1fc80131682001459f8047058e0b8c3688a53149a1c2c0d981e500c20a8c00f843c800b1b44000839d02e20d3c00c89a714be16cc1ef80f7025235540028787051a2a844b58393098a03ac5a986ed15c62f9400b83d90fb2037c1c14013805a0036006801308d61eb4000869f10a610ac4068813001e0e741ee843500321b2c1578132802700341ee80010036002c064800d001e0f743d689a7002200045a0841d00c2004c00e8adb07be138c52682d319222cfc3858a311476034c2788c3f19ca0b1c0ea802b00ad006e1f689f6801b0f74008800b001a006c36888ab12ae27dc0f28b3f16b6011c064810280370004006800f07ba269c00c833d0f5a1a7c429842b073a26343688161183a0d6c41d87d50fa6107c24b83cb0326224426c4019934e295c53e8a52801b002c000800f02e23b143d684f31b7e335421d833b00221d8c7c98ce9043e1e545ac82a11a1600344558b3f1cea3d4c1728dab1b6a04e440f842d168237a406b802112b623247e08d5d095600942b784e91d9a3da4092400d99aa10ec0088763043e2d641508d0b001600643ca8ce91d8a1eb42798dbf001e269c19d800102e23e4c5a0824915b637a40768d711aba2db446485fd0c3e058c32d8d11108632f400d8b3f1cea13dc26f8f531b562d8406b81dd1d9a3f04773866701723da40118acb0019006e00789a70002002c00880610052107406483f907ba2bec52f85b3149a1c2c0d9878707ce0eb436f869d18ee006a014c171069e0fe41ee87ad134e2f5408c82db167e01dc3858a7f07be03dc0948787127a0a344aa80fb130e0a2a012c01901921b940238023159606b41698bb4804714e4163841b034100863bf88370b3224d44ad86d308f62b6a008c00f0021007e0e78070801f002c00081cd0016000408d400b803e002c0008029001e06c400f82570016000406b8b4706aa2d04515840f036e145c678851d0e5211bc183827503060c5404780251156336c6028531036225bc353802109fe17542e8802302cd00a65a083df0f0a1e1c5fe82a6804b1b44065809e8047105c1e6807f197500860e781cb0201007e5a0800f00160004030801f1156297c3d6812908ca0f7c07b89a70e1629f453f8787146e0a3407d8987020d007e5a080610f5a000449c800f001606c4298833b01ae03dc57d80f3004216344558def07ba24f4602896f19aa10ec3b18d711af22d641508d0b1d8a1a9c7e08e8b0f2a1eb42798dbf1e0600046f4855d02a221b45b6865f19d2357421685fd025a1cd457085ad1dce1a9433389e1078e008c7398dab034e22e417b83b100da106c29881b119de0a6c63c8c25011e031400f40239aba3b147e08e8b162222e417b83b10ce201b474587951ae233bc2208763004609bc0b240239b560ada010c1b1074203841048020801f2cdc41b874d001628cc13b8b37106e00a4005874d1466000407b8aa104ae1dfc42685a9168214c4442804902e20d540308517001e11bc28e80f102fa0c1c13a802317fa255449e80250a2900a659b88370e9a002c3bf88ab146604a400087ad1682018413b8531134e0f7407b8afb01d214bc4aa893d0d3a145426a8831130e04741df402587ca1502011c06101e2213429880410eba124c03785730305006e0fc83630eba09743e5400f80c206ec16f80c68017006c3b187ad0016000400783a300460f744d386c5180e26145bf89f702e60a3412e8855180a12b44b680548047004c19d8f690efe1eb45db8fc11f262cfc5a084f71cea02dc745865f1aba09fc0e982a11ae2335427c8b0909b63c0c762842d1b563d4c58780c315462de414a8ecd099e12aa00fc02f095e0d4c35b400f80361eb4005800107ba003c3628839015e261428d8ddd05760b4c4fb88550045003e1ee8b3f00361eb4000800f13ee142426882d30dda12ba007c00b090e269c61a8b4107ba006c3d68b3f1462269c02380010812007c13c83d9050209ec00786b305a60764257808d1735008e4c284ad180a1b8c4b686e106e611ec5268a570226131c24b889b15921fb200fc08f027615e4426400d8a7201840d681af167e011c20482c5005e251404683090af204240e18543001a09740ba401b8016004659b877f106e1eb42cc86d302ee11fa006cb3f008e102409d8307011a309402e82f3012e0e0a005c00101ae2d1c5a0800b134e00341ee87ad167e06c4288804700c20b24298800106ca1024162801b003e0b8c1ec8161001e3204642859b19de31e45248787031a097418a808f12aa25141888130801f1b544aa854a801b2d040308b3f0016269c298800101ae2d1c59b88370e9a0b1400787ad15f616e43bf8a61021e004459b88370efe29843d68001109a311c03e84eb171e0974006401181e6004436a86d30a1221cc0c4846d04ba1d22008c8371901003e00080d7168e2cfc162835500fa0de2005cb3f16820b2400781b1008e144400f80011682003c00883dd0f5a269c0058b3f0f0e25545218a4915f6))) (q (q (ReplayFast.packedGroup 4 0x9745bf4009966a2cf43628839190100165a08b39167a00040308b350f5a269c4c283dd13ee2b6c59b8ddd00322bec41c80110d8a003c163841d180e2d9c6318787051a097442a800512aa224400b870b0b02020c26480071432002200bc891134e2b6c59b8b3914a6274c0418a1480032cf40008b388027126c5014011959e004a004c25f00120042009c97d14ba1552008c34d12da259a007cb3b1672003c0008b3c801f2ce459f8b4316762cd459e80af134e0f7435f80508007000c59e400d968e23d44de80668017291c5218a0a8007000c5a1400793660152002c52102fd000e002800100060f744c289f68007001400789a70002000c59f80068007002c06480050d8a000c0028b8680072d0400583f9058e0044023800f000a003417180050002003c0058b4100c210743628839134e00443d68afb000626145b38c811bba0a3412e8b9f11e622443858181142900364d38001000f297c1ef8d550f0e0142002c00b0192001c59f801300160fe400280010f5a0f744ab895b02c227dc0a48482800f22ac002c00b0192003c4d38adb16820004002843515a60034008800b000e2cfc1fe8047058e005c073815b09c606cc3c3828d0c422a842be867f048e15cc07c40178016003c0088007167e0b1c02383fd080a2b4c00c8001134e) (ReplayFast.packedGroup 2 0xb240008afb130a1eb46408b7f051a32143c3825d11221d744cb806100160f940414009869e0132003c0010019000e0018b3880032cec000400596762d0c59a8b3d107200444d386c50002003c59c8b410f5a26141ee89f715b62cdc0308005180a25b40048787051a265c1f2898b002e318c0098006802f)) (q (ReplayFast.packedGroup 1 0x1c00280090bb20002004cb39001600140078511000e0b24265845f08c20024000c00100172cdc59a82aa80032cd40078b390132001429886c51072) (ReplayFast.packedGroup 0 0x32cec0018b41167a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 10, ReplayFast.get4 done.1 0] = [0x40008400800400000804000000000000000001000a000000410000080000000, 0x40008800800400000804000000000000000001000a000000410000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008400800400000804000000000000000001000a000000410000080000000, 0x40008800800400000804000000000000000001000a000000410000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 10
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400800400000804000000000000000001000a000000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008400800400000804000000000000000001000a000000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 85, 87, 100, 174, 183, 206, 219, 230, 235, 250] 0x40008400800400000804000000000000000001000a000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800400000804000000000000000001000a000000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008800800400000804000000000000000001000a000000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 85, 87, 100, 174, 183, 206, 219, 231, 235, 250] 0x40008800800400000804000000000000000001000a000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
